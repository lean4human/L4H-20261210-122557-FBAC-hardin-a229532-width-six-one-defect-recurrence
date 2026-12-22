import D5.S3.StatisticalMechanics.Potts.CrossedStripDefectsWide.HardinA229532Strip
import D5.S3.StatisticalMechanics.Potts.StripDefects.HardinA229584StripData
import D5.S3.StatisticalMechanics.Potts.StripDefects.DefectTransfer
import D5.S3.Combinatorics.TraceAvoidingArrays.HardinA233177Canonical
import Mathlib.Logic.Equiv.Fin.Basic
import HardinA229532Split.Certificate

/-! The width-six one-defect recurrence from the split certificate.

This restates `result` of the trureturing module `HardinA229532Strip`
(1161e97e) for its count `a`, using `HardinA229532Split.Certificate` in place of
its `finite_certificate` and `base_certificate`. The proof follows the trureturing
proof in separate steps. The linear recurrence is proved for any sequence whose
values match the transfer totals, so the count `a` is unfolded only in `scale`. -/

open scoped BigOperators
open D5.S3.StatisticalMechanics.Potts.StripDefects
open D5.S3.Combinatorics.TraceAvoidingArrays
open DefectTransfer (bondDefects defects literalCount lumped_count forward forward_shift)
open HardinA229584StripData (Row horizontal)
open D5.S3.StatisticalMechanics.Potts.CrossedStripDefectsWide
open WidthSix
open HardinA233177Canonical (Canonical canonical_pattern_card)
open HardinA229532StripData
open HardinA229532Strip (a)

namespace HardinA229532Split

open HardinA229532Split.Certificate (finite_certificate base_certificate)

theorem labelled (m : ℕ) :
    (literalCount (q := 3) horizontal between 1 (m + 1) : ℤ) =
      dotProduct initial ((T ^ m).mulVec terminal) := by
  apply lumped_count horizontal between id (bondDefects between) Valid cl T initial terminal 1
    (fun _ _ => rfl)
  · intro p d h
    exact finite_certificate.1 p ⟨d, by have := h.1; omega⟩ h
  · intro p d h r hr
    exact finite_certificate.2.1 p ⟨d, by have := h.1; omega⟩ h r hr
  · intro p d h s
    exact finite_certificate.2.2.1 p ⟨d, by have := h.1; omega⟩ h s
  · exact finite_certificate.2.2.2.1
  · exact finite_certificate.2.2.2.2.1

theorem tab (i : Fin 21) : forward T initial i.val = W i := by
  induction i using Fin.induction with
  | zero => exact finite_certificate.2.2.2.2.2.1.1.symm
  | succ i ih =>
    rw [forward, Fin.val_succ, Function.iterate_succ_apply']
    change Matrix.vecMul (forward T initial i.val) T = W i.succ
    change forward T initial i.val = W i.castSucc at ih
    rw [ih]
    exact (finite_certificate.2.2.2.2.2.1.2 i).symm

theorem poly : forward T initial (2 + 18) =
    ∑ j : Fin 18, (![-25, 240, 204, -6334, 6468, 42628, -83203, -34136, 160400, -40816, -108224, 56184, 23849, -19128, 340, 1854, -436, 36] j : ℤ) • forward T initial (2 + j.val) := by
  rw [tab ⟨20, by omega⟩]
  simp_rw [show ∀ j : Fin 18, forward T initial (2 + j.val) = W ⟨2 + j.val, by omega⟩
    from fun j => tab ⟨2 + j.val, by omega⟩]
  exact finite_certificate.2.2.2.2.2.2

theorem scale (m : ℕ) (hm : 1 ≤ m) :
    literalCount (q := 3) horizontal between 1 (m + 1) = 6 * a (m + 1) := by
  classical
  let S : (Fin (m + 1) × Fin 6 → Fin 3) → Prop := fun A =>
    defects horizontal between (List.ofFn fun i j => A (i, j)) = 1
  have invariant : ∀ e : Equiv.Perm (Fin 3), ∀ A, S (e ∘ A) ↔ S A := by
    intro e A
    change defects horizontal between _ = 1 ↔ _
    rw [show (List.ofFn fun i j => (e ∘ A) (i, j)) =
      (List.ofFn fun i j => A (i, j)).map (fun r => e ∘ r) by rw [List.map_ofFn]; rfl,
      DefectTransfer.relabel_defects]
  have nonconstant : ∀ A, S A → ∃ x y, A x ≠ A y := by
    intro A h
    by_contra he
    push_neg at he
    have const : A = fun _ => A (0, 0) := funext fun x => he x (0, 0)
    change defects horizontal between _ = 1 at h
    rw [const] at h
    simp only [List.ofFn_const] at h
    rw [DefectTransfer.constant_defects] at h
    have cards : horizontal.card = 5 ∧ between.card = 10 := by decide +kernel
    rw [cards.1, cards.2] at h
    omega
  have orbit := @canonical_pattern_card (Fin (m + 1) × Fin 6) inferInstance
    (LinearOrder.lift' finProdFinEquiv finProdFinEquiv.injective) S invariant nonconstant
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype] at orbit
  unfold literalCount a
  convert orbit using 1
  apply congrArg (fun x : ℕ => 6 * x)
  apply congrArg Finset.card
  ext A
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, S]

theorem bridge (m : ℕ) (hm : 1 ≤ m) :
    dotProduct initial ((T ^ m).mulVec terminal) = 6 * (a (m + 1) : ℤ) := by
  rw [← labelled, scale m hm]
  push_cast
  rfl

theorem shifted (n : ℕ) : dotProduct initial ((T ^ (n + 1 + 18)).mulVec terminal) =
    ∑ j : Fin 18, (![-25, 240, 204, -6334, 6468, 42628, -83203, -34136, 160400, -40816, -108224, 56184, 23849, -19128, 340, 1854, -436, 36] j : ℤ) *
      dotProduct initial ((T ^ (n + 1 + j.val)).mulVec terminal) := by
  cases n with
  | zero =>
    simp only [Nat.zero_add]
    simp_rw [Matrix.dotProduct_mulVec, ← DefectTransfer.forward_eq]
    rw [tab ⟨19, by omega⟩]
    simp_rw [show ∀ j : Fin 18, forward T initial (1 + j.val) = W ⟨1 + j.val, by omega⟩
      from fun j => tab ⟨1 + j.val, by omega⟩]
    exact base_certificate
  | succ m =>
    simpa only [Nat.succ_eq_add_one, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
      (forward_shift T initial terminal 18 2 ![-25, 240, 204, -6334, 6468, 42628, -83203, -34136, 160400, -40816, -108224, 56184, 23849, -19128, 340, 1854, -436, 36] poly m)

theorem recurrence (f : ℕ → ℕ)
    (hf : ∀ m, 1 ≤ m → dotProduct initial ((T ^ m).mulVec terminal) = 6 * (f (m + 1) : ℤ))
    (n : ℕ) : (f (n + 20) : ℤ) = 36 * f (n + 19) - 436 * f (n + 18) + 1854 * f (n + 17) + 340 * f (n + 16) - 19128 * f (n + 15) + 23849 * f (n + 14) + 56184 * f (n + 13) - 108224 * f (n + 12) - 40816 * f (n + 11) + 160400 * f (n + 10) - 34136 * f (n + 9) - 83203 * f (n + 8) + 42628 * f (n + 7) + 6468 * f (n + 6) - 6334 * f (n + 5) + 204 * f (n + 4) + 240 * f (n + 3) - 25 * f (n + 2) := by
  have h := shifted n
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ,
    Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.val_one] at h
  have h0 := hf (n + 1) (by omega)
  have h1 := hf (n + 2) (by omega)
  have h2 := hf (n + 3) (by omega)
  have h3 := hf (n + 4) (by omega)
  have h4 := hf (n + 5) (by omega)
  have h5 := hf (n + 6) (by omega)
  have h6 := hf (n + 7) (by omega)
  have h7 := hf (n + 8) (by omega)
  have h8 := hf (n + 9) (by omega)
  have h9 := hf (n + 10) (by omega)
  have h10 := hf (n + 11) (by omega)
  have h11 := hf (n + 12) (by omega)
  have h12 := hf (n + 13) (by omega)
  have h13 := hf (n + 14) (by omega)
  have h14 := hf (n + 15) (by omega)
  have h15 := hf (n + 16) (by omega)
  have h16 := hf (n + 17) (by omega)
  have h17 := hf (n + 18) (by omega)
  have h18 := hf (n + 19) (by omega)
  simp only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] at h h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18] at h
  norm_num only [Nat.reduceAdd, zero_add] at h
  linarith

theorem result (n : ℕ) : (a (n + 20) : ℤ) = 36 * a (n + 19) - 436 * a (n + 18) + 1854 * a (n + 17) + 340 * a (n + 16) - 19128 * a (n + 15) + 23849 * a (n + 14) + 56184 * a (n + 13) - 108224 * a (n + 12) - 40816 * a (n + 11) + 160400 * a (n + 10) - 34136 * a (n + 9) - 83203 * a (n + 8) + 42628 * a (n + 7) + 6468 * a (n + 6) - 6334 * a (n + 5) + 204 * a (n + 4) + 240 * a (n + 3) - 25 * a (n + 2) :=
  recurrence a bridge n

end HardinA229532Split
