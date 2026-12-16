module

public import Clean.Backends.Plonky3.Print
public import Clean.Examples.FibonacciVm.Ensemble
public import Clean.Utils.Primes

@[expose] public section

open Clean.Air.Flat

def main : IO Unit := do
  let ens := fibonacciEnsemble (p := pBabybear)
  let exportProgram (e : FormalEnsemble (ZMod pBabybear) fieldTriple .logUp) := do
    match Backends.Plonky3.Print.ensembleToRust e 100000 with
    | .ok rust => IO.print rust
    | .error error => throw (IO.userError error)
  exportProgram ens
  if hs : ∀ c ∈ ens.ensemble.tables, Enabled.Supported c then
    IO.println "pub mod fixed {"
    exportProgram (ens.enable fibonacciProfile hs)
    IO.println "}"
  else
    throw (IO.userError "Fibonacci rows require in-bounds expressions and channel lookups")
