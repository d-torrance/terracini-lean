module

public import RankCertificate.Basic

/-!
# The integer matrices of the rank certificates

The certificates in `TerraciniLemma/CubicCertificates/` and `TerraciniLemma/AHCertificates/` are
checked by `decide +kernel` against the matrices defined here: tangent vectors to the Veronese
cone at integer points, at chosen monomials. The definitions are plain computable functions on
lists of integers, and this file imports only Macaulean's checker
(`RankCertificate.Basic`). So the certificate files, whose kernel checks take most of
the build, do not depend on the rest of the project and are not rebuilt when it changes.

Their meaning is proved elsewhere: `CubicBaseCases` for `baseMatrix`, and `DegreeCertificate`
for `degMatrix`.

* §A — cubics at points of a coordinate lattice (`baseMatrix`), for the cubic induction;
* §B — any degree, at all monomials (`degMatrix`).
-/

@[expose] public section

/-! ### §A — Cubics -/

/-- Coordinate `a` lies in block `β`. -/
def inBlockN (β a : Nat) : Bool := 3 * β ≤ a && a < 3 * β + 3

/-- The monomial `x_a x_b x_c` meets every block `β < i`, i.e. lies outside
`P̂₀ + ⋯ + P̂_{i-1}`. -/
def meetsBlocks (i a b c : Nat) : Bool :=
  (List.range i).all fun β => inBlockN β a || inBlockN β b || inBlockN β c

/-- The rows: the monomials `x_a x_b x_c`, `a ≤ b ≤ c < N`, meeting every block `β < i`. -/
def baseRows (N i : Nat) : List (Nat × Nat × Nat) :=
  (List.range N).flatMap fun a => (List.range N).flatMap fun b => (List.range N).filterMap
    fun c => if a ≤ b ∧ b ≤ c ∧ meetsBlocks i a b c then some (a, b, c) else none

/-- `∂(x_a x_b x_c)/∂x_j` at the integer point `p`. -/
def tangentEntry (p : List Int) (j a b c : Nat) : Int :=
  (if a = j then p.getD b 0 * p.getD c 0 else 0) + (if b = j then p.getD a 0 * p.getD c 0 else 0)
    + (if c = j then p.getD a 0 * p.getD b 0 else 0)

/-- Points listed by location: each entry is a location (a list of lattice indices) and the
points placed there. -/
abbrev LocatedPoints := List (List Nat × List (List Int))

/-- All the listed points. -/
def allPoints (data : LocatedPoints) : List (List Int) := data.flatMap (·.2)

/-- The matrix of the tangent vectors at the listed points (columns, one per point and
coordinate direction: column `j + N k` is the `k`-th point in direction `j`), restricted to the
rows `baseRows N i`. It is given by its entries, which the kernel computes directly from the
monomial and the point (this is much cheaper than indexing into a computed list of rows). -/
def baseMatrix (N i : Nat) (data : LocatedPoints) (r col : Nat) : Int :=
  tangentEntry ((allPoints data).getD (col / N) []) (col % N) ((baseRows N i).getD r (0, 0, 0)).1
    ((baseRows N i).getD r (0, 0, 0)).2.1 ((baseRows N i).getD r (0, 0, 0)).2.2

/-! ### §B — Any degree -/

namespace DegreeCertificate

/-- `∂ x^s / ∂ xⱼ` at the integer point `p`, for a monomial `s` given by its variable indices. -/
def monoEntry (p : List Int) (j : Nat) (s : List Nat) : Int :=
  (s.count j : Int) * ((s.erase j).map fun a => p.getD a 0).prod

/-- The matrix of tangent vectors at the points `pts` of `𝕜^N` (column `j + N k`: the `k`-th
point, direction `eⱼ`), at the monomials `rows`. -/
def degMatrix (N : Nat) (rows : List (List Nat)) (pts : List (List Int)) (r col : Nat) : Int :=
  monoEntry (pts.getD (col / N) []) (col % N) (rows.getD r [])

/-- The nondecreasing lists of length `e` with entries `< N`, each starting at `≥ a`. -/
def monosFrom (N : Nat) : Nat → Nat → List (List Nat)
  | 0, _ => [[]]
  | e + 1, a => ((List.range N).filter (a ≤ ·)).flatMap fun b => (monosFrom N e b).map (b :: ·)

/-- All monomials of degree `e` in `N` variables. -/
def allMonos (N e : Nat) : List (List Nat) := monosFrom N e 0

/-- The rows are monomials of degree `e` in `N` variables. -/
def validRows (N e : Nat) (rows : List (List Nat)) : Bool :=
  rows.all fun s => s.length == e && s.all (· < N)

end DegreeCertificate
