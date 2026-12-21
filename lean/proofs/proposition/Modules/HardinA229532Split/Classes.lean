import D5.S3.StatisticalMechanics.Potts.CrossedStripDefectsWide.WidthSix.HardinA229532StripData
import D5.S3.StatisticalMechanics.Potts.StripDefects.HardinA229584StripData
import D5.S3.StatisticalMechanics.Potts.StripDefects.DefectTransfer
import D5.S3.Combinatorics.TraceAvoidingArrays.HardinA233172DiagonalStrip
import D5.S3.Combinatorics.TraceAvoidingArrays.HardinA233177Canonical
import HardinA229532Split.Top
import HardinA229532Split.Proper1
import HardinA229532Split.Proper2
import HardinA229532Split.Proper3
import HardinA229532Split.Proper4
import HardinA229532Split.Proper5
import HardinA229532Split.Defect1
import HardinA229532Split.Defect2
import HardinA229532Split.Defect3
import HardinA229532Split.Defect4
import HardinA229532Split.Defect5
import HardinA229532Split.Defect6

/-! Transfer counts into every target class.

This restates `transition_counts` of the trureturing module
`WidthSix.HardinA229532StripClasses` (1161e97e) over the split class modules:
a row is relabelled to its canonical representative, and the target class
selects `HardinA229532Split.Top` or one of the class sections. -/

open scoped BigOperators
open D5.S3.StatisticalMechanics.Potts.StripDefects
open D5.S3.Combinatorics.TraceAvoidingArrays
open DefectTransfer (bondDefects)
open HardinA229584StripData (Row horizontal)
open D5.S3.StatisticalMechanics.Potts.CrossedStripDefectsWide.WidthSix
open HardinA229532StripData
open HardinA233177Canonical (canonical_exists_unique)

namespace HardinA229532Split.Classes

theorem class_relabel (e : Equiv.Perm (Fin 3)) (p : Row) (d : ℕ) :
    cl (e ∘ p) d = cl p d := by
  simp only [cl, HardinA233172DiagonalStrip.boundaryClass,
    bondDefects, Function.comp_apply, ne_eq, e.injective.eq_iff]

theorem bond_relabel (e : Equiv.Perm (Fin 3))
    (E : Finset (Fin 6 × Fin 6)) (p r : Row) :
    bondDefects E (e ∘ p) (e ∘ r) = bondDefects E p r := by
  simp only [bondDefects, Function.comp_apply, ne_eq, e.injective.eq_iff]

theorem transition_counts : ∀ p (d : Fin 2), Valid p d.val → ∀ s : Fin 31,
    (∑ r : Row, if bondDefects between p r + bondDefects horizontal r r ≤ d.val ∧
      cl r (d.val - (bondDefects between p r + bondDefects horizontal r r)) = s
      then (1 : ℤ) else 0) = T (cl p d.val) s := by
  intro p d hp s
  obtain ⟨p', ⟨hnormal, e, he⟩, _⟩ := canonical_exists_unique p
  have hv : Valid p' d.val := by
    rw [he]
    simpa only [Valid, bond_relabel] using hp
  have ht : (∑ r : Row, if bondDefects between p' r + bondDefects horizontal r r ≤ d.val ∧
      cl r (d.val - (bondDefects between p' r + bondDefects horizontal r r)) = s
      then (1 : ℤ) else 0) = T (cl p' d.val) s := by
    by_cases hs : s.val < 10
    · let j : Fin 10 := ⟨s.val, hs⟩
      have he : s = j.castAdd 21 := rfl
      rw [he]
      exact HardinA229532Split.Top.transition_counts j p' d hv
    · obtain ⟨j, hj⟩ : ∃ j : Fin 21, s = j.natAdd 10 := by
        refine ⟨⟨s.val - 10, by omega⟩, ?_⟩
        apply Fin.ext
        dsimp
        omega
      rw [hj]
      fin_cases j
      · exact HardinA229532Split.Class10.transition_counts p' d hv hnormal
      · exact HardinA229532Split.Class11.transition_counts p' d hv hnormal
      · exact HardinA229532Split.Class12.transition_counts p' d hv hnormal
      · exact HardinA229532Split.Class13.transition_counts p' d hv hnormal
      · exact HardinA229532Split.Class14.transition_counts p' d hv hnormal
      · exact HardinA229532Split.Class15.transition_counts p' d hv hnormal
      · exact HardinA229532Split.Class16.transition_counts p' d hv hnormal
      · exact HardinA229532Split.Class17.transition_counts p' d hv hnormal
      · exact HardinA229532Split.Class18.transition_counts p' d hv hnormal
      · exact HardinA229532Split.Class19.transition_counts p' d hv hnormal
      · exact HardinA229532Split.Class20.transition_counts p' d hv hnormal
      · exact HardinA229532Split.Class21.transition_counts p' d hv hnormal
      · exact HardinA229532Split.Class22.transition_counts p' d hv hnormal
      · exact HardinA229532Split.Class23.transition_counts p' d hv hnormal
      · exact HardinA229532Split.Class24.transition_counts p' d hv hnormal
      · exact HardinA229532Split.Class25.transition_counts p' d hv hnormal
      · exact HardinA229532Split.Class26.transition_counts p' d hv hnormal
      · exact HardinA229532Split.Class27.transition_counts p' d hv hnormal
      · exact HardinA229532Split.Class28.transition_counts p' d hv hnormal
      · exact HardinA229532Split.Class29.transition_counts p' d hv hnormal
      · exact HardinA229532Split.Class30.transition_counts p' d hv hnormal
  rw [he] at ht
  let E : Row ≃ Row := Equiv.piCongrRight fun _ : Fin 6 => e
  rw [← E.sum_comp] at ht
  change (∑ r : Row, if bondDefects between (e ∘ p) (e ∘ r) +
    bondDefects horizontal (e ∘ r) (e ∘ r) ≤ d.val ∧
    cl (e ∘ r) (d.val - (bondDefects between (e ∘ p) (e ∘ r) +
      bondDefects horizontal (e ∘ r) (e ∘ r))) = s then (1 : ℤ) else 0) =
    T (cl (e ∘ p) d.val) s at ht
  simpa only [bond_relabel, class_relabel] using ht

end HardinA229532Split.Classes
