module

public import Clean.Circomlib.Poseidon.Generic

@[expose] public section

open Clean

/-
Poseidon Hash Circuit Implementation

The generic implementation lives in `Clean.Circomlib.Poseidon.Generic` and
follows circomlib's optimized six-phase schedule over any prime field `F p`.
This module provides the BN254 arity-specific aliases for input arities 2
through 16, as well as the BLS12-381 arity-specific aliases under
`Circomlib.Poseidon.BLS12_381` for input arities 1 through 16.

Original circomlib source:
https://github.com/iden3/circomlib/blob/master/circuits/poseidon.circom
-/

namespace Circomlib.Poseidon

open Specs.Poseidon (F F_BLS12_381)
open Specs.PoseidonOptimized (params_t3 params_t4)

namespace Poseidon2

/-- The verified two-input BN254 Poseidon circuit, obtained by specializing the
generic circuit to state width three. -/
def circuit : FormalCircuit F (fields 2) field :=
  Circomlib.Poseidon.circuit params_t3

end Poseidon2

namespace Poseidon3

/-- The verified three-input BN254 Poseidon circuit, obtained by specializing the
generic circuit to state width four. -/
def circuit : FormalCircuit F (fields 3) field :=
  Circomlib.Poseidon.circuit params_t4

end Poseidon3

namespace Poseidon4

def circuit : FormalCircuit F (fields 4) field :=
  Circomlib.Poseidon.circuit Specs.PoseidonOptimized.params_t5

end Poseidon4

namespace Poseidon5

def circuit : FormalCircuit F (fields 5) field :=
  Circomlib.Poseidon.circuit Specs.PoseidonOptimized.params_t6

end Poseidon5

namespace Poseidon6

def circuit : FormalCircuit F (fields 6) field :=
  Circomlib.Poseidon.circuit Specs.PoseidonOptimized.params_t7

end Poseidon6

namespace Poseidon7

def circuit : FormalCircuit F (fields 7) field :=
  Circomlib.Poseidon.circuit Specs.PoseidonOptimized.params_t8

end Poseidon7

namespace Poseidon8

def circuit : FormalCircuit F (fields 8) field :=
  Circomlib.Poseidon.circuit Specs.PoseidonOptimized.params_t9

end Poseidon8

namespace Poseidon9

def circuit : FormalCircuit F (fields 9) field :=
  Circomlib.Poseidon.circuit Specs.PoseidonOptimized.params_t10

end Poseidon9

namespace Poseidon10

def circuit : FormalCircuit F (fields 10) field :=
  Circomlib.Poseidon.circuit Specs.PoseidonOptimized.params_t11

end Poseidon10

namespace Poseidon11

def circuit : FormalCircuit F (fields 11) field :=
  Circomlib.Poseidon.circuit Specs.PoseidonOptimized.params_t12

end Poseidon11

namespace Poseidon12

def circuit : FormalCircuit F (fields 12) field :=
  Circomlib.Poseidon.circuit Specs.PoseidonOptimized.params_t13

end Poseidon12

namespace Poseidon13

def circuit : FormalCircuit F (fields 13) field :=
  Circomlib.Poseidon.circuit Specs.PoseidonOptimized.params_t14

end Poseidon13

namespace Poseidon14

def circuit : FormalCircuit F (fields 14) field :=
  Circomlib.Poseidon.circuit Specs.PoseidonOptimized.params_t15

end Poseidon14

namespace Poseidon15

def circuit : FormalCircuit F (fields 15) field :=
  Circomlib.Poseidon.circuit Specs.PoseidonOptimized.params_t16

end Poseidon15

namespace Poseidon16

def circuit : FormalCircuit F (fields 16) field :=
  Circomlib.Poseidon.circuit Specs.PoseidonOptimized.params_t17

end Poseidon16

namespace BLS12_381

namespace Poseidon1

def circuit : FormalCircuit F_BLS12_381 (fields 1) field :=
  Circomlib.Poseidon.circuit Specs.PoseidonOptimized.BLS12_381.params_t2

end Poseidon1

namespace Poseidon2

def circuit : FormalCircuit F_BLS12_381 (fields 2) field :=
  Circomlib.Poseidon.circuit Specs.PoseidonOptimized.BLS12_381.params_t3

end Poseidon2

namespace Poseidon3

def circuit : FormalCircuit F_BLS12_381 (fields 3) field :=
  Circomlib.Poseidon.circuit Specs.PoseidonOptimized.BLS12_381.params_t4

end Poseidon3

namespace Poseidon4

def circuit : FormalCircuit F_BLS12_381 (fields 4) field :=
  Circomlib.Poseidon.circuit Specs.PoseidonOptimized.BLS12_381.params_t5

end Poseidon4

namespace Poseidon5

def circuit : FormalCircuit F_BLS12_381 (fields 5) field :=
  Circomlib.Poseidon.circuit Specs.PoseidonOptimized.BLS12_381.params_t6

end Poseidon5

namespace Poseidon6

def circuit : FormalCircuit F_BLS12_381 (fields 6) field :=
  Circomlib.Poseidon.circuit Specs.PoseidonOptimized.BLS12_381.params_t7

end Poseidon6

namespace Poseidon7

def circuit : FormalCircuit F_BLS12_381 (fields 7) field :=
  Circomlib.Poseidon.circuit Specs.PoseidonOptimized.BLS12_381.params_t8

end Poseidon7

namespace Poseidon8

def circuit : FormalCircuit F_BLS12_381 (fields 8) field :=
  Circomlib.Poseidon.circuit Specs.PoseidonOptimized.BLS12_381.params_t9

end Poseidon8

namespace Poseidon9

def circuit : FormalCircuit F_BLS12_381 (fields 9) field :=
  Circomlib.Poseidon.circuit Specs.PoseidonOptimized.BLS12_381.params_t10

end Poseidon9

namespace Poseidon10

def circuit : FormalCircuit F_BLS12_381 (fields 10) field :=
  Circomlib.Poseidon.circuit Specs.PoseidonOptimized.BLS12_381.params_t11

end Poseidon10

namespace Poseidon11

def circuit : FormalCircuit F_BLS12_381 (fields 11) field :=
  Circomlib.Poseidon.circuit Specs.PoseidonOptimized.BLS12_381.params_t12

end Poseidon11

namespace Poseidon12

def circuit : FormalCircuit F_BLS12_381 (fields 12) field :=
  Circomlib.Poseidon.circuit Specs.PoseidonOptimized.BLS12_381.params_t13

end Poseidon12

namespace Poseidon13

def circuit : FormalCircuit F_BLS12_381 (fields 13) field :=
  Circomlib.Poseidon.circuit Specs.PoseidonOptimized.BLS12_381.params_t14

end Poseidon13

namespace Poseidon14

def circuit : FormalCircuit F_BLS12_381 (fields 14) field :=
  Circomlib.Poseidon.circuit Specs.PoseidonOptimized.BLS12_381.params_t15

end Poseidon14

namespace Poseidon15

def circuit : FormalCircuit F_BLS12_381 (fields 15) field :=
  Circomlib.Poseidon.circuit Specs.PoseidonOptimized.BLS12_381.params_t16

end Poseidon15

namespace Poseidon16

def circuit : FormalCircuit F_BLS12_381 (fields 16) field :=
  Circomlib.Poseidon.circuit Specs.PoseidonOptimized.BLS12_381.params_t17

end Poseidon16

end BLS12_381

end Circomlib.Poseidon
