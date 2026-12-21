import D5.S3.StatisticalMechanics.Potts.CrossedStripDefectsWide.WidthSix.HardinA229532StripData
import D5.S3.StatisticalMechanics.Potts.StripDefects.HardinA229584StripData
import D5.S3.StatisticalMechanics.Potts.StripDefects.DefectTransfer
import D5.S3.Combinatorics.TraceAvoidingArrays.HardinA233177Canonical
import HardinA229532Split.Canon
import HardinA229532Split.ProperB

/-! Transfer counts into the defective target classes 20 to 25.

Each section restates `transition_counts` of the trureturing module
`WidthSix.HardinA229532StripClassS` (1161e97e) for one class `S`.
The rows are split by `HardinA229532Split.Canon.cover_zero` and `cover_one`
into one kernel decision per prefix of four colours. A proper prefix with budget
zero is refined by its fifth colour, so each decision checks at most four valid
rows `p` against the 729 rows `r`. -/

open scoped BigOperators
open D5.S3.StatisticalMechanics.Potts.StripDefects
open D5.S3.Combinatorics.TraceAvoidingArrays
open DefectTransfer (bondDefects)
open HardinA229584StripData (Row horizontal)
open D5.S3.StatisticalMechanics.Potts.CrossedStripDefectsWide.WidthSix
open HardinA229532StripData
open HardinA233177Canonical (Canonical)

namespace HardinA229532Split.Class20

private theorem zero_0010 : ∀ p : Row, p 0 = 0 → p 1 = 0 → p 2 = 1 → p 3 = 0 →
    Canon.RestD 20 0 p := by
  decide +kernel

private theorem zero_0012 : ∀ p : Row, p 0 = 0 → p 1 = 0 → p 2 = 1 → p 3 = 2 →
    Canon.RestD 20 0 p := by
  decide +kernel

private theorem zero_0100 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 0 → p 3 = 0 →
    Canon.RestD 20 0 p := by
  decide +kernel

private theorem zero_01010 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 0 → p 3 = 1 → p 4 = 0 →
    Canon.RestD 20 0 p := by
  decide +kernel

private theorem zero_01011 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 0 → p 3 = 1 → p 4 = 1 →
    Canon.RestD 20 0 p := by
  decide +kernel

private theorem zero_01012 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 0 → p 3 = 1 → p 4 = 2 →
    Canon.RestD 20 0 p := by
  decide +kernel

private theorem zero_01020 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 0 → p 3 = 2 → p 4 = 0 →
    Canon.RestD 20 0 p := by
  decide +kernel

private theorem zero_01021 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 0 → p 3 = 2 → p 4 = 1 →
    Canon.RestD 20 0 p := by
  decide +kernel

private theorem zero_01022 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 0 → p 3 = 2 → p 4 = 2 →
    Canon.RestD 20 0 p := by
  decide +kernel

private theorem zero_0110 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 1 → p 3 = 0 →
    Canon.RestD 20 0 p := by
  decide +kernel

private theorem zero_0112 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 1 → p 3 = 2 →
    Canon.RestD 20 0 p := by
  decide +kernel

private theorem zero_01200 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 2 → p 3 = 0 → p 4 = 0 →
    Canon.RestD 20 0 p := by
  decide +kernel

private theorem zero_01201 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 2 → p 3 = 0 → p 4 = 1 →
    Canon.RestD 20 0 p := by
  decide +kernel

private theorem zero_01202 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 2 → p 3 = 0 → p 4 = 2 →
    Canon.RestD 20 0 p := by
  decide +kernel

private theorem zero_01210 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 2 → p 3 = 1 → p 4 = 0 →
    Canon.RestD 20 0 p := by
  decide +kernel

private theorem zero_01211 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 2 → p 3 = 1 → p 4 = 1 →
    Canon.RestD 20 0 p := by
  decide +kernel

private theorem zero_01212 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 2 → p 3 = 1 → p 4 = 2 →
    Canon.RestD 20 0 p := by
  decide +kernel

private theorem zero_0122 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 2 → p 3 = 2 →
    Canon.RestD 20 0 p := by
  decide +kernel

private theorem one_0101 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 0 → p 3 = 1 →
    Canon.RestD 20 1 p := by
  decide +kernel

private theorem one_0102 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 0 → p 3 = 2 →
    Canon.RestD 20 1 p := by
  decide +kernel

private theorem one_0120 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 2 → p 3 = 0 →
    Canon.RestD 20 1 p := by
  decide +kernel

private theorem one_0121 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 2 → p 3 = 1 →
    Canon.RestD 20 1 p := by
  decide +kernel

theorem transition_counts : ∀ p (d : Fin 2), Valid p d.val → Canonical p →
    (∑ r : Row, if bondDefects between p r + bondDefects horizontal r r ≤ d.val ∧
      cl r (d.val - (bondDefects between p r + bondDefects horizontal r r)) = 20
      then (1 : ℤ) else 0) = T (cl p d.val) 20 := by
  intro p d hp hn
  fin_cases d
  · rcases Canon.cover_zero p hn hp with h | h | h | h | h | h | h | h | h | h
    · exact zero_0010 p h.1 h.2.1 h.2.2.1 h.2.2.2 hn hp
    · exact zero_0012 p h.1 h.2.1 h.2.2.1 h.2.2.2 hn hp
    · exact zero_0100 p h.1 h.2.1 h.2.2.1 h.2.2.2 hn hp
    · rcases Canon.three (p 4) with h4 | h4 | h4
      · exact zero_01010 p h.1 h.2.1 h.2.2.1 h.2.2.2 h4 hn hp
      · exact zero_01011 p h.1 h.2.1 h.2.2.1 h.2.2.2 h4 hn hp
      · exact zero_01012 p h.1 h.2.1 h.2.2.1 h.2.2.2 h4 hn hp
    · rcases Canon.three (p 4) with h4 | h4 | h4
      · exact zero_01020 p h.1 h.2.1 h.2.2.1 h.2.2.2 h4 hn hp
      · exact zero_01021 p h.1 h.2.1 h.2.2.1 h.2.2.2 h4 hn hp
      · exact zero_01022 p h.1 h.2.1 h.2.2.1 h.2.2.2 h4 hn hp
    · exact zero_0110 p h.1 h.2.1 h.2.2.1 h.2.2.2 hn hp
    · exact zero_0112 p h.1 h.2.1 h.2.2.1 h.2.2.2 hn hp
    · rcases Canon.three (p 4) with h4 | h4 | h4
      · exact zero_01200 p h.1 h.2.1 h.2.2.1 h.2.2.2 h4 hn hp
      · exact zero_01201 p h.1 h.2.1 h.2.2.1 h.2.2.2 h4 hn hp
      · exact zero_01202 p h.1 h.2.1 h.2.2.1 h.2.2.2 h4 hn hp
    · rcases Canon.three (p 4) with h4 | h4 | h4
      · exact zero_01210 p h.1 h.2.1 h.2.2.1 h.2.2.2 h4 hn hp
      · exact zero_01211 p h.1 h.2.1 h.2.2.1 h.2.2.2 h4 hn hp
      · exact zero_01212 p h.1 h.2.1 h.2.2.1 h.2.2.2 h4 hn hp
    · exact zero_0122 p h.1 h.2.1 h.2.2.1 h.2.2.2 hn hp
  · rcases Canon.cover_one p hn hp with h | h | h | h
    · exact one_0101 p h.1 h.2.1 h.2.2.1 h.2.2.2 hn hp
    · exact one_0102 p h.1 h.2.1 h.2.2.1 h.2.2.2 hn hp
    · exact one_0120 p h.1 h.2.1 h.2.2.1 h.2.2.2 hn hp
    · exact one_0121 p h.1 h.2.1 h.2.2.1 h.2.2.2 hn hp

end HardinA229532Split.Class20

namespace HardinA229532Split.Class21

private theorem zero_0010 : ∀ p : Row, p 0 = 0 → p 1 = 0 → p 2 = 1 → p 3 = 0 →
    Canon.RestD 21 0 p := by
  decide +kernel

private theorem zero_0012 : ∀ p : Row, p 0 = 0 → p 1 = 0 → p 2 = 1 → p 3 = 2 →
    Canon.RestD 21 0 p := by
  decide +kernel

private theorem zero_0100 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 0 → p 3 = 0 →
    Canon.RestD 21 0 p := by
  decide +kernel

private theorem zero_01010 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 0 → p 3 = 1 → p 4 = 0 →
    Canon.RestD 21 0 p := by
  decide +kernel

private theorem zero_01011 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 0 → p 3 = 1 → p 4 = 1 →
    Canon.RestD 21 0 p := by
  decide +kernel

private theorem zero_01012 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 0 → p 3 = 1 → p 4 = 2 →
    Canon.RestD 21 0 p := by
  decide +kernel

private theorem zero_01020 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 0 → p 3 = 2 → p 4 = 0 →
    Canon.RestD 21 0 p := by
  decide +kernel

private theorem zero_01021 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 0 → p 3 = 2 → p 4 = 1 →
    Canon.RestD 21 0 p := by
  decide +kernel

private theorem zero_01022 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 0 → p 3 = 2 → p 4 = 2 →
    Canon.RestD 21 0 p := by
  decide +kernel

private theorem zero_0110 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 1 → p 3 = 0 →
    Canon.RestD 21 0 p := by
  decide +kernel

private theorem zero_0112 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 1 → p 3 = 2 →
    Canon.RestD 21 0 p := by
  decide +kernel

private theorem zero_01200 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 2 → p 3 = 0 → p 4 = 0 →
    Canon.RestD 21 0 p := by
  decide +kernel

private theorem zero_01201 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 2 → p 3 = 0 → p 4 = 1 →
    Canon.RestD 21 0 p := by
  decide +kernel

private theorem zero_01202 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 2 → p 3 = 0 → p 4 = 2 →
    Canon.RestD 21 0 p := by
  decide +kernel

private theorem zero_01210 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 2 → p 3 = 1 → p 4 = 0 →
    Canon.RestD 21 0 p := by
  decide +kernel

private theorem zero_01211 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 2 → p 3 = 1 → p 4 = 1 →
    Canon.RestD 21 0 p := by
  decide +kernel

private theorem zero_01212 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 2 → p 3 = 1 → p 4 = 2 →
    Canon.RestD 21 0 p := by
  decide +kernel

private theorem zero_0122 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 2 → p 3 = 2 →
    Canon.RestD 21 0 p := by
  decide +kernel

private theorem one_0101 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 0 → p 3 = 1 →
    Canon.RestD 21 1 p := by
  decide +kernel

private theorem one_0102 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 0 → p 3 = 2 →
    Canon.RestD 21 1 p := by
  decide +kernel

private theorem one_0120 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 2 → p 3 = 0 →
    Canon.RestD 21 1 p := by
  decide +kernel

private theorem one_0121 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 2 → p 3 = 1 →
    Canon.RestD 21 1 p := by
  decide +kernel

theorem transition_counts : ∀ p (d : Fin 2), Valid p d.val → Canonical p →
    (∑ r : Row, if bondDefects between p r + bondDefects horizontal r r ≤ d.val ∧
      cl r (d.val - (bondDefects between p r + bondDefects horizontal r r)) = 21
      then (1 : ℤ) else 0) = T (cl p d.val) 21 := by
  intro p d hp hn
  fin_cases d
  · rcases Canon.cover_zero p hn hp with h | h | h | h | h | h | h | h | h | h
    · exact zero_0010 p h.1 h.2.1 h.2.2.1 h.2.2.2 hn hp
    · exact zero_0012 p h.1 h.2.1 h.2.2.1 h.2.2.2 hn hp
    · exact zero_0100 p h.1 h.2.1 h.2.2.1 h.2.2.2 hn hp
    · rcases Canon.three (p 4) with h4 | h4 | h4
      · exact zero_01010 p h.1 h.2.1 h.2.2.1 h.2.2.2 h4 hn hp
      · exact zero_01011 p h.1 h.2.1 h.2.2.1 h.2.2.2 h4 hn hp
      · exact zero_01012 p h.1 h.2.1 h.2.2.1 h.2.2.2 h4 hn hp
    · rcases Canon.three (p 4) with h4 | h4 | h4
      · exact zero_01020 p h.1 h.2.1 h.2.2.1 h.2.2.2 h4 hn hp
      · exact zero_01021 p h.1 h.2.1 h.2.2.1 h.2.2.2 h4 hn hp
      · exact zero_01022 p h.1 h.2.1 h.2.2.1 h.2.2.2 h4 hn hp
    · exact zero_0110 p h.1 h.2.1 h.2.2.1 h.2.2.2 hn hp
    · exact zero_0112 p h.1 h.2.1 h.2.2.1 h.2.2.2 hn hp
    · rcases Canon.three (p 4) with h4 | h4 | h4
      · exact zero_01200 p h.1 h.2.1 h.2.2.1 h.2.2.2 h4 hn hp
      · exact zero_01201 p h.1 h.2.1 h.2.2.1 h.2.2.2 h4 hn hp
      · exact zero_01202 p h.1 h.2.1 h.2.2.1 h.2.2.2 h4 hn hp
    · rcases Canon.three (p 4) with h4 | h4 | h4
      · exact zero_01210 p h.1 h.2.1 h.2.2.1 h.2.2.2 h4 hn hp
      · exact zero_01211 p h.1 h.2.1 h.2.2.1 h.2.2.2 h4 hn hp
      · exact zero_01212 p h.1 h.2.1 h.2.2.1 h.2.2.2 h4 hn hp
    · exact zero_0122 p h.1 h.2.1 h.2.2.1 h.2.2.2 hn hp
  · rcases Canon.cover_one p hn hp with h | h | h | h
    · exact one_0101 p h.1 h.2.1 h.2.2.1 h.2.2.2 hn hp
    · exact one_0102 p h.1 h.2.1 h.2.2.1 h.2.2.2 hn hp
    · exact one_0120 p h.1 h.2.1 h.2.2.1 h.2.2.2 hn hp
    · exact one_0121 p h.1 h.2.1 h.2.2.1 h.2.2.2 hn hp

end HardinA229532Split.Class21

namespace HardinA229532Split.Class22

private theorem zero_0010 : ∀ p : Row, p 0 = 0 → p 1 = 0 → p 2 = 1 → p 3 = 0 →
    Canon.RestD 22 0 p := by
  decide +kernel

private theorem zero_0012 : ∀ p : Row, p 0 = 0 → p 1 = 0 → p 2 = 1 → p 3 = 2 →
    Canon.RestD 22 0 p := by
  decide +kernel

private theorem zero_0100 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 0 → p 3 = 0 →
    Canon.RestD 22 0 p := by
  decide +kernel

private theorem zero_01010 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 0 → p 3 = 1 → p 4 = 0 →
    Canon.RestD 22 0 p := by
  decide +kernel

private theorem zero_01011 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 0 → p 3 = 1 → p 4 = 1 →
    Canon.RestD 22 0 p := by
  decide +kernel

private theorem zero_01012 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 0 → p 3 = 1 → p 4 = 2 →
    Canon.RestD 22 0 p := by
  decide +kernel

private theorem zero_01020 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 0 → p 3 = 2 → p 4 = 0 →
    Canon.RestD 22 0 p := by
  decide +kernel

private theorem zero_01021 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 0 → p 3 = 2 → p 4 = 1 →
    Canon.RestD 22 0 p := by
  decide +kernel

private theorem zero_01022 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 0 → p 3 = 2 → p 4 = 2 →
    Canon.RestD 22 0 p := by
  decide +kernel

private theorem zero_0110 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 1 → p 3 = 0 →
    Canon.RestD 22 0 p := by
  decide +kernel

private theorem zero_0112 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 1 → p 3 = 2 →
    Canon.RestD 22 0 p := by
  decide +kernel

private theorem zero_01200 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 2 → p 3 = 0 → p 4 = 0 →
    Canon.RestD 22 0 p := by
  decide +kernel

private theorem zero_01201 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 2 → p 3 = 0 → p 4 = 1 →
    Canon.RestD 22 0 p := by
  decide +kernel

private theorem zero_01202 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 2 → p 3 = 0 → p 4 = 2 →
    Canon.RestD 22 0 p := by
  decide +kernel

private theorem zero_01210 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 2 → p 3 = 1 → p 4 = 0 →
    Canon.RestD 22 0 p := by
  decide +kernel

private theorem zero_01211 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 2 → p 3 = 1 → p 4 = 1 →
    Canon.RestD 22 0 p := by
  decide +kernel

private theorem zero_01212 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 2 → p 3 = 1 → p 4 = 2 →
    Canon.RestD 22 0 p := by
  decide +kernel

private theorem zero_0122 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 2 → p 3 = 2 →
    Canon.RestD 22 0 p := by
  decide +kernel

private theorem one_0101 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 0 → p 3 = 1 →
    Canon.RestD 22 1 p := by
  decide +kernel

private theorem one_0102 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 0 → p 3 = 2 →
    Canon.RestD 22 1 p := by
  decide +kernel

private theorem one_0120 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 2 → p 3 = 0 →
    Canon.RestD 22 1 p := by
  decide +kernel

private theorem one_0121 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 2 → p 3 = 1 →
    Canon.RestD 22 1 p := by
  decide +kernel

theorem transition_counts : ∀ p (d : Fin 2), Valid p d.val → Canonical p →
    (∑ r : Row, if bondDefects between p r + bondDefects horizontal r r ≤ d.val ∧
      cl r (d.val - (bondDefects between p r + bondDefects horizontal r r)) = 22
      then (1 : ℤ) else 0) = T (cl p d.val) 22 := by
  intro p d hp hn
  fin_cases d
  · rcases Canon.cover_zero p hn hp with h | h | h | h | h | h | h | h | h | h
    · exact zero_0010 p h.1 h.2.1 h.2.2.1 h.2.2.2 hn hp
    · exact zero_0012 p h.1 h.2.1 h.2.2.1 h.2.2.2 hn hp
    · exact zero_0100 p h.1 h.2.1 h.2.2.1 h.2.2.2 hn hp
    · rcases Canon.three (p 4) with h4 | h4 | h4
      · exact zero_01010 p h.1 h.2.1 h.2.2.1 h.2.2.2 h4 hn hp
      · exact zero_01011 p h.1 h.2.1 h.2.2.1 h.2.2.2 h4 hn hp
      · exact zero_01012 p h.1 h.2.1 h.2.2.1 h.2.2.2 h4 hn hp
    · rcases Canon.three (p 4) with h4 | h4 | h4
      · exact zero_01020 p h.1 h.2.1 h.2.2.1 h.2.2.2 h4 hn hp
      · exact zero_01021 p h.1 h.2.1 h.2.2.1 h.2.2.2 h4 hn hp
      · exact zero_01022 p h.1 h.2.1 h.2.2.1 h.2.2.2 h4 hn hp
    · exact zero_0110 p h.1 h.2.1 h.2.2.1 h.2.2.2 hn hp
    · exact zero_0112 p h.1 h.2.1 h.2.2.1 h.2.2.2 hn hp
    · rcases Canon.three (p 4) with h4 | h4 | h4
      · exact zero_01200 p h.1 h.2.1 h.2.2.1 h.2.2.2 h4 hn hp
      · exact zero_01201 p h.1 h.2.1 h.2.2.1 h.2.2.2 h4 hn hp
      · exact zero_01202 p h.1 h.2.1 h.2.2.1 h.2.2.2 h4 hn hp
    · rcases Canon.three (p 4) with h4 | h4 | h4
      · exact zero_01210 p h.1 h.2.1 h.2.2.1 h.2.2.2 h4 hn hp
      · exact zero_01211 p h.1 h.2.1 h.2.2.1 h.2.2.2 h4 hn hp
      · exact zero_01212 p h.1 h.2.1 h.2.2.1 h.2.2.2 h4 hn hp
    · exact zero_0122 p h.1 h.2.1 h.2.2.1 h.2.2.2 hn hp
  · rcases Canon.cover_one p hn hp with h | h | h | h
    · exact one_0101 p h.1 h.2.1 h.2.2.1 h.2.2.2 hn hp
    · exact one_0102 p h.1 h.2.1 h.2.2.1 h.2.2.2 hn hp
    · exact one_0120 p h.1 h.2.1 h.2.2.1 h.2.2.2 hn hp
    · exact one_0121 p h.1 h.2.1 h.2.2.1 h.2.2.2 hn hp

end HardinA229532Split.Class22

namespace HardinA229532Split.Class23

private theorem zero_0010 : ∀ p : Row, p 0 = 0 → p 1 = 0 → p 2 = 1 → p 3 = 0 →
    Canon.RestD 23 0 p := by
  decide +kernel

private theorem zero_0012 : ∀ p : Row, p 0 = 0 → p 1 = 0 → p 2 = 1 → p 3 = 2 →
    Canon.RestD 23 0 p := by
  decide +kernel

private theorem zero_0100 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 0 → p 3 = 0 →
    Canon.RestD 23 0 p := by
  decide +kernel

private theorem zero_01010 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 0 → p 3 = 1 → p 4 = 0 →
    Canon.RestD 23 0 p := by
  decide +kernel

private theorem zero_01011 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 0 → p 3 = 1 → p 4 = 1 →
    Canon.RestD 23 0 p := by
  decide +kernel

private theorem zero_01012 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 0 → p 3 = 1 → p 4 = 2 →
    Canon.RestD 23 0 p := by
  decide +kernel

private theorem zero_01020 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 0 → p 3 = 2 → p 4 = 0 →
    Canon.RestD 23 0 p := by
  decide +kernel

private theorem zero_01021 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 0 → p 3 = 2 → p 4 = 1 →
    Canon.RestD 23 0 p := by
  decide +kernel

private theorem zero_01022 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 0 → p 3 = 2 → p 4 = 2 →
    Canon.RestD 23 0 p := by
  decide +kernel

private theorem zero_0110 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 1 → p 3 = 0 →
    Canon.RestD 23 0 p := by
  decide +kernel

private theorem zero_0112 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 1 → p 3 = 2 →
    Canon.RestD 23 0 p := by
  decide +kernel

private theorem zero_01200 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 2 → p 3 = 0 → p 4 = 0 →
    Canon.RestD 23 0 p := by
  decide +kernel

private theorem zero_01201 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 2 → p 3 = 0 → p 4 = 1 →
    Canon.RestD 23 0 p := by
  decide +kernel

private theorem zero_01202 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 2 → p 3 = 0 → p 4 = 2 →
    Canon.RestD 23 0 p := by
  decide +kernel

private theorem zero_01210 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 2 → p 3 = 1 → p 4 = 0 →
    Canon.RestD 23 0 p := by
  decide +kernel

private theorem zero_01211 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 2 → p 3 = 1 → p 4 = 1 →
    Canon.RestD 23 0 p := by
  decide +kernel

private theorem zero_01212 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 2 → p 3 = 1 → p 4 = 2 →
    Canon.RestD 23 0 p := by
  decide +kernel

private theorem zero_0122 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 2 → p 3 = 2 →
    Canon.RestD 23 0 p := by
  decide +kernel

private theorem one_0101 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 0 → p 3 = 1 →
    Canon.RestD 23 1 p := by
  decide +kernel

private theorem one_0102 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 0 → p 3 = 2 →
    Canon.RestD 23 1 p := by
  decide +kernel

private theorem one_0120 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 2 → p 3 = 0 →
    Canon.RestD 23 1 p := by
  decide +kernel

private theorem one_0121 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 2 → p 3 = 1 →
    Canon.RestD 23 1 p := by
  decide +kernel

theorem transition_counts : ∀ p (d : Fin 2), Valid p d.val → Canonical p →
    (∑ r : Row, if bondDefects between p r + bondDefects horizontal r r ≤ d.val ∧
      cl r (d.val - (bondDefects between p r + bondDefects horizontal r r)) = 23
      then (1 : ℤ) else 0) = T (cl p d.val) 23 := by
  intro p d hp hn
  fin_cases d
  · rcases Canon.cover_zero p hn hp with h | h | h | h | h | h | h | h | h | h
    · exact zero_0010 p h.1 h.2.1 h.2.2.1 h.2.2.2 hn hp
    · exact zero_0012 p h.1 h.2.1 h.2.2.1 h.2.2.2 hn hp
    · exact zero_0100 p h.1 h.2.1 h.2.2.1 h.2.2.2 hn hp
    · rcases Canon.three (p 4) with h4 | h4 | h4
      · exact zero_01010 p h.1 h.2.1 h.2.2.1 h.2.2.2 h4 hn hp
      · exact zero_01011 p h.1 h.2.1 h.2.2.1 h.2.2.2 h4 hn hp
      · exact zero_01012 p h.1 h.2.1 h.2.2.1 h.2.2.2 h4 hn hp
    · rcases Canon.three (p 4) with h4 | h4 | h4
      · exact zero_01020 p h.1 h.2.1 h.2.2.1 h.2.2.2 h4 hn hp
      · exact zero_01021 p h.1 h.2.1 h.2.2.1 h.2.2.2 h4 hn hp
      · exact zero_01022 p h.1 h.2.1 h.2.2.1 h.2.2.2 h4 hn hp
    · exact zero_0110 p h.1 h.2.1 h.2.2.1 h.2.2.2 hn hp
    · exact zero_0112 p h.1 h.2.1 h.2.2.1 h.2.2.2 hn hp
    · rcases Canon.three (p 4) with h4 | h4 | h4
      · exact zero_01200 p h.1 h.2.1 h.2.2.1 h.2.2.2 h4 hn hp
      · exact zero_01201 p h.1 h.2.1 h.2.2.1 h.2.2.2 h4 hn hp
      · exact zero_01202 p h.1 h.2.1 h.2.2.1 h.2.2.2 h4 hn hp
    · rcases Canon.three (p 4) with h4 | h4 | h4
      · exact zero_01210 p h.1 h.2.1 h.2.2.1 h.2.2.2 h4 hn hp
      · exact zero_01211 p h.1 h.2.1 h.2.2.1 h.2.2.2 h4 hn hp
      · exact zero_01212 p h.1 h.2.1 h.2.2.1 h.2.2.2 h4 hn hp
    · exact zero_0122 p h.1 h.2.1 h.2.2.1 h.2.2.2 hn hp
  · rcases Canon.cover_one p hn hp with h | h | h | h
    · exact one_0101 p h.1 h.2.1 h.2.2.1 h.2.2.2 hn hp
    · exact one_0102 p h.1 h.2.1 h.2.2.1 h.2.2.2 hn hp
    · exact one_0120 p h.1 h.2.1 h.2.2.1 h.2.2.2 hn hp
    · exact one_0121 p h.1 h.2.1 h.2.2.1 h.2.2.2 hn hp

end HardinA229532Split.Class23

namespace HardinA229532Split.Class24

private theorem zero_0010 : ∀ p : Row, p 0 = 0 → p 1 = 0 → p 2 = 1 → p 3 = 0 →
    Canon.RestD 24 0 p := by
  decide +kernel

private theorem zero_0012 : ∀ p : Row, p 0 = 0 → p 1 = 0 → p 2 = 1 → p 3 = 2 →
    Canon.RestD 24 0 p := by
  decide +kernel

private theorem zero_0100 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 0 → p 3 = 0 →
    Canon.RestD 24 0 p := by
  decide +kernel

private theorem zero_01010 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 0 → p 3 = 1 → p 4 = 0 →
    Canon.RestD 24 0 p := by
  decide +kernel

private theorem zero_01011 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 0 → p 3 = 1 → p 4 = 1 →
    Canon.RestD 24 0 p := by
  decide +kernel

private theorem zero_01012 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 0 → p 3 = 1 → p 4 = 2 →
    Canon.RestD 24 0 p := by
  decide +kernel

private theorem zero_01020 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 0 → p 3 = 2 → p 4 = 0 →
    Canon.RestD 24 0 p := by
  decide +kernel

private theorem zero_01021 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 0 → p 3 = 2 → p 4 = 1 →
    Canon.RestD 24 0 p := by
  decide +kernel

private theorem zero_01022 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 0 → p 3 = 2 → p 4 = 2 →
    Canon.RestD 24 0 p := by
  decide +kernel

private theorem zero_0110 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 1 → p 3 = 0 →
    Canon.RestD 24 0 p := by
  decide +kernel

private theorem zero_0112 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 1 → p 3 = 2 →
    Canon.RestD 24 0 p := by
  decide +kernel

private theorem zero_01200 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 2 → p 3 = 0 → p 4 = 0 →
    Canon.RestD 24 0 p := by
  decide +kernel

private theorem zero_01201 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 2 → p 3 = 0 → p 4 = 1 →
    Canon.RestD 24 0 p := by
  decide +kernel

private theorem zero_01202 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 2 → p 3 = 0 → p 4 = 2 →
    Canon.RestD 24 0 p := by
  decide +kernel

private theorem zero_01210 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 2 → p 3 = 1 → p 4 = 0 →
    Canon.RestD 24 0 p := by
  decide +kernel

private theorem zero_01211 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 2 → p 3 = 1 → p 4 = 1 →
    Canon.RestD 24 0 p := by
  decide +kernel

private theorem zero_01212 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 2 → p 3 = 1 → p 4 = 2 →
    Canon.RestD 24 0 p := by
  decide +kernel

private theorem zero_0122 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 2 → p 3 = 2 →
    Canon.RestD 24 0 p := by
  decide +kernel

private theorem one_0101 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 0 → p 3 = 1 →
    Canon.RestD 24 1 p := by
  decide +kernel

private theorem one_0102 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 0 → p 3 = 2 →
    Canon.RestD 24 1 p := by
  decide +kernel

private theorem one_0120 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 2 → p 3 = 0 →
    Canon.RestD 24 1 p := by
  decide +kernel

private theorem one_0121 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 2 → p 3 = 1 →
    Canon.RestD 24 1 p := by
  decide +kernel

theorem transition_counts : ∀ p (d : Fin 2), Valid p d.val → Canonical p →
    (∑ r : Row, if bondDefects between p r + bondDefects horizontal r r ≤ d.val ∧
      cl r (d.val - (bondDefects between p r + bondDefects horizontal r r)) = 24
      then (1 : ℤ) else 0) = T (cl p d.val) 24 := by
  intro p d hp hn
  fin_cases d
  · rcases Canon.cover_zero p hn hp with h | h | h | h | h | h | h | h | h | h
    · exact zero_0010 p h.1 h.2.1 h.2.2.1 h.2.2.2 hn hp
    · exact zero_0012 p h.1 h.2.1 h.2.2.1 h.2.2.2 hn hp
    · exact zero_0100 p h.1 h.2.1 h.2.2.1 h.2.2.2 hn hp
    · rcases Canon.three (p 4) with h4 | h4 | h4
      · exact zero_01010 p h.1 h.2.1 h.2.2.1 h.2.2.2 h4 hn hp
      · exact zero_01011 p h.1 h.2.1 h.2.2.1 h.2.2.2 h4 hn hp
      · exact zero_01012 p h.1 h.2.1 h.2.2.1 h.2.2.2 h4 hn hp
    · rcases Canon.three (p 4) with h4 | h4 | h4
      · exact zero_01020 p h.1 h.2.1 h.2.2.1 h.2.2.2 h4 hn hp
      · exact zero_01021 p h.1 h.2.1 h.2.2.1 h.2.2.2 h4 hn hp
      · exact zero_01022 p h.1 h.2.1 h.2.2.1 h.2.2.2 h4 hn hp
    · exact zero_0110 p h.1 h.2.1 h.2.2.1 h.2.2.2 hn hp
    · exact zero_0112 p h.1 h.2.1 h.2.2.1 h.2.2.2 hn hp
    · rcases Canon.three (p 4) with h4 | h4 | h4
      · exact zero_01200 p h.1 h.2.1 h.2.2.1 h.2.2.2 h4 hn hp
      · exact zero_01201 p h.1 h.2.1 h.2.2.1 h.2.2.2 h4 hn hp
      · exact zero_01202 p h.1 h.2.1 h.2.2.1 h.2.2.2 h4 hn hp
    · rcases Canon.three (p 4) with h4 | h4 | h4
      · exact zero_01210 p h.1 h.2.1 h.2.2.1 h.2.2.2 h4 hn hp
      · exact zero_01211 p h.1 h.2.1 h.2.2.1 h.2.2.2 h4 hn hp
      · exact zero_01212 p h.1 h.2.1 h.2.2.1 h.2.2.2 h4 hn hp
    · exact zero_0122 p h.1 h.2.1 h.2.2.1 h.2.2.2 hn hp
  · rcases Canon.cover_one p hn hp with h | h | h | h
    · exact one_0101 p h.1 h.2.1 h.2.2.1 h.2.2.2 hn hp
    · exact one_0102 p h.1 h.2.1 h.2.2.1 h.2.2.2 hn hp
    · exact one_0120 p h.1 h.2.1 h.2.2.1 h.2.2.2 hn hp
    · exact one_0121 p h.1 h.2.1 h.2.2.1 h.2.2.2 hn hp

end HardinA229532Split.Class24

namespace HardinA229532Split.Class25

private theorem zero_0010 : ∀ p : Row, p 0 = 0 → p 1 = 0 → p 2 = 1 → p 3 = 0 →
    Canon.RestD 25 0 p := by
  decide +kernel

private theorem zero_0012 : ∀ p : Row, p 0 = 0 → p 1 = 0 → p 2 = 1 → p 3 = 2 →
    Canon.RestD 25 0 p := by
  decide +kernel

private theorem zero_0100 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 0 → p 3 = 0 →
    Canon.RestD 25 0 p := by
  decide +kernel

private theorem zero_01010 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 0 → p 3 = 1 → p 4 = 0 →
    Canon.RestD 25 0 p := by
  decide +kernel

private theorem zero_01011 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 0 → p 3 = 1 → p 4 = 1 →
    Canon.RestD 25 0 p := by
  decide +kernel

private theorem zero_01012 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 0 → p 3 = 1 → p 4 = 2 →
    Canon.RestD 25 0 p := by
  decide +kernel

private theorem zero_01020 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 0 → p 3 = 2 → p 4 = 0 →
    Canon.RestD 25 0 p := by
  decide +kernel

private theorem zero_01021 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 0 → p 3 = 2 → p 4 = 1 →
    Canon.RestD 25 0 p := by
  decide +kernel

private theorem zero_01022 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 0 → p 3 = 2 → p 4 = 2 →
    Canon.RestD 25 0 p := by
  decide +kernel

private theorem zero_0110 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 1 → p 3 = 0 →
    Canon.RestD 25 0 p := by
  decide +kernel

private theorem zero_0112 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 1 → p 3 = 2 →
    Canon.RestD 25 0 p := by
  decide +kernel

private theorem zero_01200 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 2 → p 3 = 0 → p 4 = 0 →
    Canon.RestD 25 0 p := by
  decide +kernel

private theorem zero_01201 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 2 → p 3 = 0 → p 4 = 1 →
    Canon.RestD 25 0 p := by
  decide +kernel

private theorem zero_01202 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 2 → p 3 = 0 → p 4 = 2 →
    Canon.RestD 25 0 p := by
  decide +kernel

private theorem zero_01210 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 2 → p 3 = 1 → p 4 = 0 →
    Canon.RestD 25 0 p := by
  decide +kernel

private theorem zero_01211 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 2 → p 3 = 1 → p 4 = 1 →
    Canon.RestD 25 0 p := by
  decide +kernel

private theorem zero_01212 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 2 → p 3 = 1 → p 4 = 2 →
    Canon.RestD 25 0 p := by
  decide +kernel

private theorem zero_0122 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 2 → p 3 = 2 →
    Canon.RestD 25 0 p := by
  decide +kernel

private theorem one_0101 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 0 → p 3 = 1 →
    Canon.RestD 25 1 p := by
  decide +kernel

private theorem one_0102 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 0 → p 3 = 2 →
    Canon.RestD 25 1 p := by
  decide +kernel

private theorem one_0120 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 2 → p 3 = 0 →
    Canon.RestD 25 1 p := by
  decide +kernel

private theorem one_0121 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 2 → p 3 = 1 →
    Canon.RestD 25 1 p := by
  decide +kernel

theorem transition_counts : ∀ p (d : Fin 2), Valid p d.val → Canonical p →
    (∑ r : Row, if bondDefects between p r + bondDefects horizontal r r ≤ d.val ∧
      cl r (d.val - (bondDefects between p r + bondDefects horizontal r r)) = 25
      then (1 : ℤ) else 0) = T (cl p d.val) 25 := by
  intro p d hp hn
  fin_cases d
  · rcases Canon.cover_zero p hn hp with h | h | h | h | h | h | h | h | h | h
    · exact zero_0010 p h.1 h.2.1 h.2.2.1 h.2.2.2 hn hp
    · exact zero_0012 p h.1 h.2.1 h.2.2.1 h.2.2.2 hn hp
    · exact zero_0100 p h.1 h.2.1 h.2.2.1 h.2.2.2 hn hp
    · rcases Canon.three (p 4) with h4 | h4 | h4
      · exact zero_01010 p h.1 h.2.1 h.2.2.1 h.2.2.2 h4 hn hp
      · exact zero_01011 p h.1 h.2.1 h.2.2.1 h.2.2.2 h4 hn hp
      · exact zero_01012 p h.1 h.2.1 h.2.2.1 h.2.2.2 h4 hn hp
    · rcases Canon.three (p 4) with h4 | h4 | h4
      · exact zero_01020 p h.1 h.2.1 h.2.2.1 h.2.2.2 h4 hn hp
      · exact zero_01021 p h.1 h.2.1 h.2.2.1 h.2.2.2 h4 hn hp
      · exact zero_01022 p h.1 h.2.1 h.2.2.1 h.2.2.2 h4 hn hp
    · exact zero_0110 p h.1 h.2.1 h.2.2.1 h.2.2.2 hn hp
    · exact zero_0112 p h.1 h.2.1 h.2.2.1 h.2.2.2 hn hp
    · rcases Canon.three (p 4) with h4 | h4 | h4
      · exact zero_01200 p h.1 h.2.1 h.2.2.1 h.2.2.2 h4 hn hp
      · exact zero_01201 p h.1 h.2.1 h.2.2.1 h.2.2.2 h4 hn hp
      · exact zero_01202 p h.1 h.2.1 h.2.2.1 h.2.2.2 h4 hn hp
    · rcases Canon.three (p 4) with h4 | h4 | h4
      · exact zero_01210 p h.1 h.2.1 h.2.2.1 h.2.2.2 h4 hn hp
      · exact zero_01211 p h.1 h.2.1 h.2.2.1 h.2.2.2 h4 hn hp
      · exact zero_01212 p h.1 h.2.1 h.2.2.1 h.2.2.2 h4 hn hp
    · exact zero_0122 p h.1 h.2.1 h.2.2.1 h.2.2.2 hn hp
  · rcases Canon.cover_one p hn hp with h | h | h | h
    · exact one_0101 p h.1 h.2.1 h.2.2.1 h.2.2.2 hn hp
    · exact one_0102 p h.1 h.2.1 h.2.2.1 h.2.2.2 hn hp
    · exact one_0120 p h.1 h.2.1 h.2.2.1 h.2.2.2 hn hp
    · exact one_0121 p h.1 h.2.1 h.2.2.1 h.2.2.2 hn hp

end HardinA229532Split.Class25
