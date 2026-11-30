import Lake
open Lake DSL

package «terraciniLean»

require MacauleanMathlib from git
  "https://github.com/d-torrance/Macaulean" @ "942d864628b573f06dce0cb7d95df34833569650" /
    "MacauleanMathlib"

require mathlib from git
  "https://github.com/leanprover-community/mathlib4" @ "v4.35.0"

@[default_target]
lean_lib «TerraciniLemma»

/-- Tests: the certificate checker rejects corrupted certificates. -/
@[default_target]
lean_lib TerraciniLemmaTest

/-- Computes the rank certificates of the base cases with Macaulay2 (via Macaulean) and
writes them to `TerraciniLemma/CubicCertificates/`. Run from the repository root:
`lake exe certificates`. -/
lean_lib Generator

lean_exe certificates where
  root := `Generator.Main

