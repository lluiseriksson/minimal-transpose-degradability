import Lake
open Lake DSL

package «minimal-transpose-deg» where
  moreLeanArgs := #["-DwarningAsError=true"]

@[default_target]
lean_lib «MinimalTransposeDeg» where
  roots := #[`MinimalTransposeDeg]
