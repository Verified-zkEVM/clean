import Lake
open Lake DSL

package Clean where
  leanOptions := #[
    ⟨`pp.unicode.fun, true⟩, -- pretty-prints `fun a ↦ b`
    ⟨`autoImplicit, false⟩,
    ⟨`relaxedAutoImplicit, false⟩]
  -- consumers that pin a release tag download the prebuilt `Clean` and `Halo2` libraries
  -- attached to that release (see `.github/workflows/release-tag.yml`) instead of compiling them
  preferReleaseBuild := true
  releaseRepo := "https://github.com/Verified-zkEVM/clean"
  -- one archive for all platforms, see `platformIndependent` below
  buildArchive := "Clean-oleans.tar.gz"
  -- a release archive only works with the toolchain it was built with
  fixedToolchain := true

@[default_target]
lean_lib Clean where
  -- every file under `Clean/` that Lake builds uses the module system; warn if a new one does not
  requiresModuleSystem := true
  -- leave platform-dependent elements out of module traces, so oleans built on Linux CI
  -- validate on every platform
  platformIndependent := true

-- not a default target: day-to-day work on the core library does not need it
lean_lib Halo2 where
  roots := #[`Clean.Halo2]
  requiresModuleSystem := true
  platformIndependent := true

-- examples are built in CI but are not part of the library that consumers download
@[default_target]
lean_lib CleanExamples where
  globs := #[.submodules `Clean.Examples]
  requiresModuleSystem := true

/-- Experimental new core: interfaces, implementations, backends as heap models. See `Clean2/`. -/
lean_lib Clean2 where
  requiresModuleSystem := true

lean_lib CleanTests where
  roots := #[`Clean.Test, `Clean.Specs.BLAKE3.ChunkProcessingTests]
  requiresModuleSystem := true

lean_exe export_fibonacci_ensemble_rust where
  root := `Clean.Examples.FibonacciVm.Rust

lean_exe export_femtocairo_flat_air_rust where
  root := `Clean.Examples.FemtoCairo.FlatAirRust

lean_exe export_opcode_vm_rust where
  root := `Clean.Examples.OpcodeVm.Rust

lean_exe export_witness_ir_reference_rust where
  root := `Clean.Backends.Plonky3.Test.Reference

lean_exe export_differential_rust where
  root := `Clean.Backends.Plonky3.Test.Differential

-- The shared elliptic-curve/finite-field theory used by Clean/Ironwood: the Lean 4.35 port of
-- daira/CompElliptic, on the bot fork. Brings CompPoly transitively.
require CompElliptic from git
  "https://github.com/mitschabaude-bot/CompElliptic.git" @ "68211e1113172c77ae7c61c70f1048fd82684b0c"

require "leanprover-community" / "mathlib" @ git "v4.35.0"
require CompPoly from git "https://github.com/Verified-zkEVM/CompPoly.git" @ "v4.35.0"

/-- Fails if a Lean file under `Clean/` is not reachable from any library or executable of this
package. CI never builds such a file, so it can break unnoticed. -/
script checkCoverage do
  let pkg ← getRootPackage
  let mut todo : Array Module := pkg.leanExes.map (·.root)
  for lib in pkg.leanLibs do
    todo := todo ++ (← lib.getModuleArray)
  let mut reached : Lean.NameSet := {}
  while h : 0 < todo.size do
    let mod := todo[todo.size - 1]
    todo := todo.pop
    if reached.contains mod.name then continue
    reached := reached.insert mod.name
    let header ← Lean.parseImports' (← IO.FS.readFile mod.leanFile) mod.leanFile.toString
    for imp in header.imports do
      if let some dep := pkg.findModule? imp.module then
        todo := todo.push dep
  let files := (← (pkg.dir / "Clean").walkDir).filter (·.extension == some "lean")
  let mut unreached := #[]
  for file in files.qsort (·.toString < ·.toString) do
    let name ← Lean.moduleNameOfFileName file pkg.dir
    unless reached.contains name do
      unreached := unreached.push name
  if unreached.isEmpty then
    IO.println s!"all {files.size} modules under Clean/ are reachable from a target"
    return 0
  IO.eprintln "modules that no library or executable reaches:"
  for name in unreached do
    IO.eprintln s!"  {name}"
  return 1
