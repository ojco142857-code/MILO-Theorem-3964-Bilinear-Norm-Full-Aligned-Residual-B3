import Lake
open Lake DSL

package Teorema3964NormaParcial where
  leanOptions := #[
    ⟨`autoImplicit, false⟩
  ]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.36.0"

@[default_target]
lean_lib Teorema3964NormaParcial

lean_lib Teorema3964NormaParcialVerificado
