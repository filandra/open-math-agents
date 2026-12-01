import OMAStatements.S_mo_402809

open scoped Matrix ComplexOrder
open OMA.S_mo_402809

/-- The conjugation symmetry as a map on matrices. -/
noncomputable def tau {L : ℕ} (A : HarmonicMatrix L) : HarmonicMatrix L :=
  fun i j => orderSign i * orderSign j * star (A (reverseOrder i) (reverseOrder j))

lemma orderSign_sq {L : ℕ} (i : HarmonicIndex L) : orderSign i * orderSign i = 1 := by
  unfold orderSign
  rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]

lemma s_pair_sq {L : ℕ} (i j : HarmonicIndex L) :
    (orderSign i * orderSign j) * (orderSign i * orderSign j) = 1 := by
  calc (orderSign i * orderSign j) * (orderSign i * orderSign j)
      = (orderSign i * orderSign i) * (orderSign j * orderSign j) := by ring
    _ = 1 * 1 := by rw [orderSign_sq, orderSign_sq]
    _ = 1 := by norm_num

lemma orderSign_star {L : ℕ} (i : HarmonicIndex L) : star (orderSign i) = orderSign i := by
  unfold orderSign
  rw [star_pow]
  simp

lemma reverseOrder_involutive {L : ℕ} : Function.Involutive (reverseOrder (L := L)) := by
  intro i
  simp [reverseOrder]

lemma reverseOrder_injective {L : ℕ} : Function.Injective (reverseOrder (L := L)) :=
  reverseOrder_involutive.injective

lemma orderSign_reverse {L : ℕ} (i : HarmonicIndex L) :
    orderSign (reverseOrder i) = orderSign i := by
  have h : ((i.2.rev).val : ℤ) - (i.1.val : ℤ) = -(((i.2.val : ℤ) - (i.1.val : ℤ))) := by
    have hv := Fin.val_rev i.2
    push_cast at hv ⊢
    omega
  simp only [orderSign, reverseOrder]
  rw [h, Int.natAbs_neg]

lemma tau_one {L : ℕ} : tau (1 : HarmonicMatrix L) = 1 := by
  funext i j
  by_cases h : i = j
  · subst h
    simp [tau, Matrix.one_apply, orderSign_sq]
  · have hne : reverseOrder i ≠ reverseOrder j := fun hh => h (reverseOrder_injective hh)
    simp [tau, Matrix.one_apply_ne hne, Matrix.one_apply_ne h]

def revEquiv (L : ℕ) : HarmonicIndex L ≃ HarmonicIndex L where
  toFun := reverseOrder
  invFun := reverseOrder
  left_inv := reverseOrder_involutive
  right_inv := reverseOrder_involutive

@[simp] lemma revEquiv_apply (L : ℕ) (k : HarmonicIndex L) : revEquiv L k = reverseOrder k := rfl

lemma sum_rev {L : ℕ} (f : HarmonicIndex L → ℂ) :
    ∑ k, f (reverseOrder k) = ∑ k, f k := by
  have h := Equiv.sum_comp (revEquiv L) f
  simpa only [revEquiv_apply] using h

lemma tau_mul {L : ℕ} (A B : HarmonicMatrix L) : tau (A * B) = tau A * tau B := by
  funext i j
  have lhs : tau (A * B) i j = ∑ k, orderSign i * orderSign j *
      (star (A (reverseOrder i) k) * star (B k (reverseOrder j))) := by
    simp only [tau, Matrix.mul_apply, star_sum, star_mul', Finset.mul_sum]
  have rhs : (tau A * tau B) i j = ∑ k, (orderSign i * orderSign k * star (A (reverseOrder i) (reverseOrder k))) *
        (orderSign k * orderSign j * star (B (reverseOrder k) (reverseOrder j))) := by
    simp only [Matrix.mul_apply, tau]
  rw [lhs, rhs, ← sum_rev]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk := orderSign_sq k
  calc orderSign i * orderSign j * (star (A (reverseOrder i) (reverseOrder k)) * star (B (reverseOrder k) (reverseOrder j)))
      = (orderSign i * orderSign j) * (orderSign k * orderSign k) *
          (star (A (reverseOrder i) (reverseOrder k)) * star (B (reverseOrder k) (reverseOrder j))) := by
          rw [hk, mul_one]
    _ = (orderSign i * orderSign k * star (A (reverseOrder i) (reverseOrder k))) *
          (orderSign k * orderSign j * star (B (reverseOrder k) (reverseOrder j))) := by ring

lemma pc_iff_tau {L : ℕ} (A : HarmonicMatrix L) : PreservesConjugation A ↔ tau A = A := by
  constructor
  · intro hPC
    funext i j
    have h := hPC i j
    have hst : star (orderSign i * orderSign j * star (A i j)) = (orderSign i * orderSign j) * A i j := by
      rw [star_mul, star_mul, orderSign_star, orderSign_star, star_star]
      ring
    show tau A i j = A i j
    simp only [tau]
    rw [h, hst, ← mul_assoc, s_pair_sq, one_mul]
  · intro h
    intro i j
    have h1 : A (reverseOrder i) (reverseOrder j) = tau A (reverseOrder i) (reverseOrder j) := by
      rw [h]
    rw [h1]
    simp only [tau, reverseOrder_involutive i, reverseOrder_involutive j,
      orderSign_reverse i, orderSign_reverse j]

theorem OMA.solution : type_of% @OMA.S_mo_402809.main := by
  intro L D hPC hPD
  have htau : tau D = D := (pc_iff_tau D).mp hPC
  have hdne : (D * Dᴴ).det ≠ 0 := ne_of_gt hPD.det_pos
  have hdetD : D.det ≠ 0 := by
    intro hz
    apply hdne
    rw [Matrix.det_mul, Matrix.det_conjTranspose, hz, zero_mul]
  have hunit : IsUnit D.det := isUnit_iff_ne_zero.mpr hdetD
  have h1 : D⁻¹ * D = 1 := Matrix.nonsing_inv_mul D hunit
  refine ⟨D⁻¹, ?_, (pc_iff_tau D⁻¹).mpr ?_⟩
  · show D⁻¹ * (D * Dᴴ) * (D⁻¹)ᴴ = 1
    rw [← Matrix.mul_assoc D⁻¹ D Dᴴ, Matrix.mul_assoc (D⁻¹ * D) Dᴴ (D⁻¹)ᴴ,
      h1, one_mul, ← Matrix.conjTranspose_mul, h1]
    exact Matrix.conjTranspose_one
  · have h3 : tau D * tau (D⁻¹) = 1 := by
      rw [← tau_mul, Matrix.mul_nonsing_inv D hunit, tau_one]
    have h4 : tau (D⁻¹) = (tau D)⁻¹ := (Matrix.inv_eq_right_inv h3).symm
    rw [h4, htau]
