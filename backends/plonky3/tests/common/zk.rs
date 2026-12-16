//! Hiding FRI example with small, test-only security parameters.

use super::setup::{Challenge, Challenger, Dft, MyCompress, MyHash, Val};
use clean_backend::{EnsembleKey, GeneratedAirSpec, StarkConfig};
use p3_baby_bear::default_babybear_poseidon2_16;
use p3_commit::ExtensionMmcs;
use p3_field::Field;
use p3_fri::{FriParameters, HidingFriPcs};
use p3_merkle_tree::MerkleTreeHidingMmcs;
use rand::rngs::StdRng;
use rand::SeedableRng;

// Two queries, a degree-four extension and two opening points require 2 * (2 + 4 * 2) rows,
// rounded up to a power of two.
pub const MINIMUM_TRACE_HEIGHT: usize = 32;

type ValMmcs = MerkleTreeHidingMmcs<
    <Val as Field>::Packing,
    <Val as Field>::Packing,
    MyHash,
    MyCompress,
    StdRng,
    2,
    8,
    5,
>;
type ChallengeMmcs = ExtensionMmcs<Val, Challenge, ValMmcs>;
type Pcs = HidingFriPcs<Val, Dft, ValMmcs, ChallengeMmcs, StdRng>;
pub type Config = StarkConfig<Pcs, Challenge, Challenger>;

pub fn config(mut rng: StdRng) -> Config {
    let perm = default_babybear_poseidon2_16();
    let hash = MyHash::new(perm.clone());
    let compress = MyCompress::new(perm.clone());
    let val_mmcs = ValMmcs::new(hash, compress, 0, StdRng::from_rng(&mut rng));
    let challenge_mmcs = ChallengeMmcs::new(val_mmcs.clone());
    let fri = FriParameters::new_testing_zk(challenge_mmcs);
    let pcs = Pcs::new(Dft::default(), val_mmcs, fri, 4, rng);
    Config::new(pcs, Challenger::new(perm))
}

pub fn key<P: GeneratedAirSpec>() -> EnsembleKey<Config, P> {
    EnsembleKey::new_zk(config, rand::make_rng(), MINIMUM_TRACE_HEIGHT).expect("invalid ZK setup")
}
