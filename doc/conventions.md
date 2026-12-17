# Code Style Conventions

This document outlines the code style conventions used in the Clean project.

## Standard Lean/Mathlib Conventions

We follow the standard Lean and Mathlib conventions for most formatting:

- **Type annotations**: Use spaces around `:` 
  - ✅ `(F : Type)`
  - ❌ `(F:Type)`

- **Assignment operator**: Use spaces around `:=`
  - ✅ `let x := 5`
  - ❌ `let x:=5`

For more details, see:
- [Mathlib style guide](https://leanprover-community.github.io/contribute/style.html)
- [Mathlib naming conventions](https://leanprover-community.github.io/contribute/naming.html)

## Local Conventions

### 1. Named Parameters

We omit spaces around `:=` in named parameters:

- ✅ `(F:=F)`, `(α:=α)`, `(constant:=constant)`
- ❌ `(F := F)`, `(α := α)`, `(constant := constant)`

### 2. Polynomial Multiplication

In polynomial expressions, we omit spaces around `*`:

- ✅ `2*a*b`, `a*b + c`, `x*y*z`
- ❌ `2 * a * b`, `a * b + c`, `x * y * z`

### 3. Exponents

Inside exponent expressions, we omit spaces around operators:

- ✅ `2^(8-o)`, `2^(n+1)`, `x^(a*b)`
- ❌ `2^(8 - o)`, `2^(n + 1)`, `x^(a * b)`

### 4. Simp Set Management

We do not modify the default `[simp]` set. Instead, add simplification lemmas to `[circuit_norm]`:

- ✅ `@[circuit_norm] lemma my_simp_lemma : ...`
- ❌ `@[simp] lemma my_simp_lemma : ...`

Use `simp only [circuit_norm]` to apply circuit-specific simplifications.

### 5. Module Organization

`Clean.lean` imports the `Clean.Circuit` prelude and one aggregator per area (`Clean.Gadgets`, `Clean.Circomlib`, `Clean.Specs`, ...). An aggregator imports the entry point of each gadget, circuit or spec in its area, and its auxiliary modules come in transitively. Modules inside the library import the modules they need: `Clean.Circuit` is fine, an aggregator never is.

Every file under `Clean/` must be reachable from a library or executable in `lakefile.lean`; `lake run checkCoverage` checks this in CI. Examples live under `Clean/Examples/` and are picked up by the `CleanExamples` glob.
