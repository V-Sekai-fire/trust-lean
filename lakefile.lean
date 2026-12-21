import Lake
open Lake DSL

package «TrustLean» where
  version := v!"0.1.0"

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.34.1"

@[default_target]
lean_lib «TrustLean» where
  roots := #[`TrustLean]

lean_lib «EGraph» where
  roots := #[`EGraph]

lean_lib «AmoLean» where
  roots := #[`AmoLean]

lean_lib «Tests» where
  roots := #[`Tests]
  globs := #[.submodules `Tests]

lean_exe vsrel_microc where
  root := `VsrelMicroC
