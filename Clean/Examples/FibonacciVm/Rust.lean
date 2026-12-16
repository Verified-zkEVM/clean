module

public import Clean.Backends.Plonky3.Print
public import Clean.Examples.FibonacciVm.Ensemble
public import Clean.Utils.Primes

@[expose] public section

open Clean.Air.Flat

def main : IO Unit := do
  let exportProgram (policy : Padding) := do
    match Backends.Plonky3.Print.ensembleToRust (fibonacciEnsemble (p := pBabybear)) policy 100000 with
    | .ok rust => IO.print rust
    | .error error => throw (IO.userError error)
  exportProgram .circuit
  IO.println "pub mod fixed {"
  exportProgram (.enabled fibonacciProfile)
  IO.println "}"
