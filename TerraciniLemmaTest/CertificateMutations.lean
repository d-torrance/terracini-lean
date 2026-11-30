import TerraciniLemma.CubicCertificates.cubicN3

/-!
# The certificate checker rejects corrupted certificates

The genuine certificate `cubicN3Cert` (a `20 × 20` minor of the tangent matrix of cubics in `ℙ³`)
passes `RankCertificate.check`, and seven corruptions of it fail, each proved by the kernel:
a changed entry of the inverse, a changed point, a different modulus, swapped columns, a larger
claimed minor, an out-of-range row index, and the modulus `1`.
-/

open RankCertificate CubicCertificates

set_option maxRecDepth 100000

/-- The genuine certificate passes. -/
example : check (baseMatrix 4 0 cubicN3Data) ((baseRows 4 0).length)
    ((allPoints cubicN3Data).length * 4) cubicN3Cert = true := by decide +kernel

/-- One entry of the inverse changed by `1`. -/
example : check (baseMatrix 4 0 cubicN3Data) ((baseRows 4 0).length)
    ((allPoints cubicN3Data).length * 4)
    { cubicN3Cert with inv := cubicN3Inv0.modify 7 (·.modify 11 (· + 1)) } = false := by
  decide +kernel

/-- One coordinate of one point changed: the certificate no longer fits the matrix. -/
example : check (baseMatrix 4 0 [([], [[1, 1, 1, (-2)], [(-1), 0, (-2), 2], [0, (-1), 2, 0],
      [2, (-2), (-2), 1], [2, 1, 0, 0]])]) ((baseRows 4 0).length)
    ((allPoints cubicN3Data).length * 4) cubicN3Cert = false := by
  decide +kernel

/-- A different prime modulus. -/
example : check (baseMatrix 4 0 cubicN3Data) ((baseRows 4 0).length)
    ((allPoints cubicN3Data).length * 4) { cubicN3Cert with modulus := 2147483629 } = false := by
  decide +kernel

/-- Two columns of the minor swapped. -/
example : check (baseMatrix 4 0 cubicN3Data) ((baseRows 4 0).length)
    ((allPoints cubicN3Data).length * 4)
    { cubicN3Cert with cols := [1, 0] ++ cubicN3Cert.cols.drop 2 } = false := by
  decide +kernel

/-- Claiming a larger minor by repeating a row index (shape check). -/
example : check (baseMatrix 4 0 cubicN3Data) ((baseRows 4 0).length)
    ((allPoints cubicN3Data).length * 4)
    { cubicN3Cert with rows := cubicN3Cert.rows ++ [0], cols := cubicN3Cert.cols ++ [0],
                       inv := cubicN3Inv0 ++ [List.replicate 21 0] } = false := by
  decide +kernel

/-- A row index out of range (shape check). -/
example : check (baseMatrix 4 0 cubicN3Data) ((baseRows 4 0).length)
    ((allPoints cubicN3Data).length * 4)
    { cubicN3Cert with rows := cubicN3Cert.rows.set 19 20 } = false := by
  decide +kernel

/-- Modulus `1`, for which every congruence holds (shape check). -/
example : check (baseMatrix 4 0 cubicN3Data) ((baseRows 4 0).length)
    ((allPoints cubicN3Data).length * 4) { cubicN3Cert with modulus := 1 } = false := by
  decide +kernel
