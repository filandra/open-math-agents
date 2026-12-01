import OMAStatements.S_mo_233457

open Finset
open scoped BigOperators

namespace Psi

/-- The denominator `D n = ∏_{k<n} (q^n - q^k)`. -/
def D (q n : ℕ) : ℕ := ∏ k ∈ Finset.range n, (q ^ n - q ^ k)

lemma D_pos {q : ℕ} (hq : 2 ≤ q) (n : ℕ) : 0 < D q n := by
  unfold D
  apply Finset.prod_pos
  intro k hk
  rw [Finset.mem_range] at hk
  have : q ^ k < q ^ n := Nat.pow_lt_pow_right (by omega) hk
  omega

lemma D_eq {q : ℕ} (_hq : 1 ≤ q) (n : ℕ) :
    D q n = (∏ k ∈ Finset.range n, q ^ k) * (∏ j ∈ Finset.range n, (q ^ (j + 1) - 1)) := by
  have step : ∀ k ∈ Finset.range n, q ^ n - q ^ k = q ^ k * (q ^ (n - k) - 1) := by
    intro k hk
    rw [Finset.mem_range] at hk
    have hk' : k ≤ n := le_of_lt hk
    have h1 : q ^ n = q ^ k * q ^ (n - k) := by
      rw [← pow_add, Nat.add_sub_cancel' hk']
    rw [h1, Nat.mul_sub_left_distrib, Nat.mul_one]
  unfold D
  rw [Finset.prod_congr rfl step, Finset.prod_mul_distrib]
  congr 1
  rw [show (∏ k ∈ Finset.range n, (q ^ (n - k) - 1))
      = ∏ k ∈ Finset.range n, (q ^ (n - 1 - k + 1) - 1) from
      Finset.prod_congr rfl (fun k hk => by
        rw [Finset.mem_range] at hk
        rw [show n - k = n - 1 - k + 1 from by omega])]
  rw [Finset.prod_range_reflect (fun j : ℕ => q ^ (j + 1) - 1) n]

lemma D_succ {q : ℕ} (hq : 1 ≤ q) (n : ℕ) : D q (n + 1) = D q n * (q ^ n * (q ^ (n + 1) - 1)) := by
  rw [D_eq hq (n + 1), D_eq hq n, Finset.prod_range_succ, Finset.prod_range_succ]
  ring

lemma two_mul_D_le {q : ℕ} (hq : 2 ≤ q) {n : ℕ} (hn : 1 ≤ n) : 2 * D q n ≤ D q (n + 1) := by
  rw [D_succ (by omega) n]
  have h1 : 2 ≤ q ^ n := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ q ^ 1 := Nat.pow_le_pow_left (by omega) 1
      _ ≤ q ^ n := Nat.pow_le_pow_right (by omega) hn
  have h2 : 1 ≤ q ^ (n + 1) - 1 := by
    have h3 : 2 ≤ q ^ (n + 1) :=
      le_trans (by rw [pow_one]; omega) (Nat.pow_le_pow_right (by omega) (by omega))
    omega
  have hf : 2 ≤ q ^ n * (q ^ (n + 1) - 1) := by
    have h3 : 0 < q ^ n := Nat.pow_pos (by omega)
    nlinarith [h1, h2, h3]
  nlinarith [hf, D_pos hq n]

lemma D_mul_two_pow_le {q : ℕ} (hq : 2 ≤ q) {k m : ℕ} (hk : 1 ≤ k) :
    D q k * 2 ^ m ≤ D q (k + m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : 2 * D q (k + m) ≤ D q (k + m + 1) := two_mul_D_le hq (by omega)
    rw [Nat.add_succ, pow_succ]
    calc D q k * (2 ^ m * 2) = D q k * 2 ^ m * 2 := by ring
      _ ≤ D q (k + m) * 2 := Nat.mul_le_mul_right _ ih
      _ ≤ D q (k + m + 1) := by rw [mul_comm]; exact h1

lemma D_succ_ge {q : ℕ} (hq : 2 ≤ q) (N : ℕ) : D q N * 2 ^ N ≤ D q (N + 1) := by
  rw [D_succ (by omega) N]
  have h1 : 2 ^ N ≤ q ^ N := Nat.pow_le_pow_left (by omega) N
  have h2 : 1 ≤ q ^ (N + 1) - 1 := by
    have h3 : 2 ≤ q ^ (N + 1) :=
      le_trans (by rw [pow_one]; omega) (Nat.pow_le_pow_right (by omega) (by omega))
    omega
  have hf : 2 ^ N ≤ q ^ N * (q ^ (N + 1) - 1) := by
    have h3 : 0 < q ^ N := Nat.pow_pos (by omega)
    nlinarith [h1, h2, h3]
  exact Nat.mul_le_mul_left _ hf

lemma two_pow_le_two_mul_D {q : ℕ} (hq : 2 ≤ q) (n : ℕ) : 2 ^ n ≤ 2 * D q n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => simp [D]
    | 1 =>
      have hD1 : D q 1 = q - 1 := by simp [D]
      rw [hD1, pow_one]
      have : 1 ≤ q - 1 := by omega
      omega
    | (n + 2) =>
      have h1 : 2 * D q (n + 1) ≤ D q (n + 2) := two_mul_D_le hq (by omega)
      have ih' := ih (n + 1) (by omega)
      rw [pow_succ]
      nlinarith [h1, ih', D_pos hq (n + 1)]

lemma D_dvd {q : ℕ} (hq : 1 ≤ q) : ∀ {n N : ℕ}, n ≤ N → D q n ∣ D q N := by
  intro n N h
  induction h with
  | refl => exact dvd_refl _
  | step _ ih =>
    rw [D_succ hq]
    exact ih.mul_right _

/-- The real summand. -/
noncomputable def f (q : ℕ) (n : ℕ) : ℝ := 1 / (D q n : ℝ)

lemma term_eq {q : ℕ} (hq : 2 ≤ q) (n : ℕ) :
    1 / (∏ k ∈ Finset.range n, ((q : ℝ) ^ n - (q : ℝ) ^ k)) = f q n := by
  have hprod : (∏ k ∈ Finset.range n, ((q : ℝ) ^ n - (q : ℝ) ^ k)) = (D q n : ℝ) := by
    unfold D
    rw [Nat.cast_prod]
    refine Finset.prod_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    have hle : q ^ k ≤ q ^ n := Nat.pow_le_pow_right (by omega) (le_of_lt hk)
    rw [Nat.cast_sub hle, Nat.cast_pow, Nat.cast_pow]
  rw [hprod]
  rfl

lemma f_pos {q : ℕ} (hq : 2 ≤ q) (n : ℕ) : 0 < f q n := by
  unfold f
  exact div_pos zero_lt_one (by exact_mod_cast D_pos hq n)

lemma f_le {q : ℕ} (hq : 2 ≤ q) (n : ℕ) : f q n ≤ 2 * (1 / 2 : ℝ) ^ n := by
  have hD : (0 : ℝ) < D q n := by exact_mod_cast D_pos hq n
  have h2 : (2 : ℝ) ^ n ≤ 2 * (D q n : ℝ) := by exact_mod_cast two_pow_le_two_mul_D hq n
  have hkey : 1 / (D q n : ℝ) ≤ 2 * (1 / 2 : ℝ) ^ n := by
    rw [div_le_iff₀ hD]
    have h5 : (2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n = 1 := by rw [← mul_pow]; norm_num
    have h6 : 2 * (1 / 2 : ℝ) ^ n * (D q n : ℝ) = (2 * (D q n : ℝ)) * (1 / 2 : ℝ) ^ n := by ring
    rw [h6]
    have h8 : (2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n ≤ (2 * (D q n : ℝ)) * (1 / 2 : ℝ) ^ n :=
      mul_le_mul h2 (le_refl _) (by positivity) (by positivity)
    rw [h5] at h8
    exact h8
  unfold f
  exact hkey

lemma summable_f {q : ℕ} (hq : 2 ≤ q) : Summable (f q) :=
  Summable.of_nonneg_of_le (fun n => (f_pos hq n).le) (fun n => f_le hq n)
    (summable_geometric_two.mul_left 2)

end Psi

theorem OMA.solution : type_of% @OMA.S_mo_233457.main := by
  intro q hq
  rw [irrational_iff_ne_rational]
  intro a b hb hx
  have hx' : (∑' n : ℕ, 1 / (∏ k ∈ Finset.range n, ((q : ℝ) ^ n - (q : ℝ) ^ k))) = ∑' n, Psi.f q n :=
    tsum_congr (fun n => Psi.term_eq hq n)
  rw [hx'] at hx
  -- WLOG b > 0
  obtain ⟨a', b', hb', hx''⟩ : ∃ a' b' : ℤ, 0 < b' ∧ (∑' n : ℕ, Psi.f q n) = (a' : ℝ) / (b' : ℝ) := by
    rcases lt_or_gt_of_ne hb with h | h
    · exact ⟨-a, -b, by omega, by rw [hx]; push_cast; ring⟩
    · exact ⟨a, b, h, hx⟩
  have hbR : (0 : ℝ) < (b' : ℝ) := by exact_mod_cast hb'
  -- choose N with 2 b' < 2^N
  obtain ⟨N, hN⟩ : ∃ N : ℕ, (2 * (b' : ℝ)) < N := exists_nat_gt _
  have hb1 : (1 : ℝ) ≤ (b' : ℝ) := by exact_mod_cast hb'
  have hN1 : 1 ≤ N := by
    have h : (1 : ℝ) < (N : ℝ) := by nlinarith [hN, hb1]
    exact_mod_cast h.le
  have hD0 : ∀ m : ℕ, (0 : ℝ) < Psi.D q m := fun m => by exact_mod_cast Psi.D_pos hq m
  have hbig : (2 * (b' : ℝ)) * (Psi.D q N : ℝ) < Psi.D q (N + 1) := by
    have h1 : (Psi.D q N : ℝ) * (2 : ℝ) ^ N ≤ Psi.D q (N + 1) := by
      exact_mod_cast Psi.D_succ_ge hq N
    have h2 : (2 : ℝ) * (b' : ℝ) < (2 : ℝ) ^ N := by
      have h3 : (N : ℝ) < (2 : ℝ) ^ N := by exact_mod_cast Nat.lt_two_pow_self (n := N)
      nlinarith [hN]
    have h4 : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
    nlinarith [h1, h2, hD0 N, h4]
  -- partial sum S = P / D N
  have hdiv : ∀ n ∈ Finset.range (N + 1), Psi.D q n ∣ Psi.D q N :=
    fun n hn => Psi.D_dvd (by omega) (by rw [Finset.mem_range] at hn; omega)
  set P := ∑ n ∈ Finset.range (N + 1), (Psi.D q N / Psi.D q n) with hP
  have hS : ∑ n ∈ Finset.range (N + 1), Psi.f q n = (P : ℝ) / (Psi.D q N : ℝ) := by
    have hterm : ∀ n ∈ Finset.range (N + 1),
        Psi.f q n = ((Psi.D q N / Psi.D q n : ℕ) : ℝ) / (Psi.D q N : ℝ) := by
      intro n hn
      unfold Psi.f
      have hd := hdiv n hn
      rw [div_eq_div_iff (ne_of_gt (hD0 n)) (ne_of_gt (hD0 N)), one_mul, ← Nat.cast_mul,
        Nat.div_mul_cancel hd]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, ← Nat.cast_sum]
  -- tail identity
  have hsum := (Psi.summable_f hq).sum_add_tsum_nat_add (N + 1)
  have htail : ∑' n : ℕ, Psi.f q (n + (N + 1))
      = (∑' n : ℕ, Psi.f q n) - ∑ n ∈ Finset.range (N + 1), Psi.f q n := by linarith
  -- tail bound
  have hbound : ∀ n : ℕ, Psi.f q (n + (N + 1)) ≤ (1 / (Psi.D q (N + 1) : ℝ)) * (1 / 2 : ℝ) ^ n := by
    intro n
    unfold Psi.f
    have hge : Psi.D q (N + 1) * 2 ^ n ≤ Psi.D q ((N + 1) + n) :=
      Psi.D_mul_two_pow_le hq (by omega)
    rw [Nat.add_comm (N + 1) n] at hge
    have hge' : (Psi.D q (N + 1) : ℝ) * (2 : ℝ) ^ n ≤ (Psi.D q (n + (N + 1)) : ℝ) := by
      exact_mod_cast hge
    have hR : (1 / (Psi.D q (N + 1) : ℝ)) * (1 / 2 : ℝ) ^ n
        = ((1 / 2 : ℝ) ^ n) / (Psi.D q (N + 1) : ℝ) := by ring
    rw [hR, div_le_div_iff₀ (hD0 _) (hD0 (N + 1)), one_mul]
    have h9 : ((1 / 2 : ℝ) ^ n) * (2 : ℝ) ^ n = 1 := by rw [← mul_pow]; norm_num
    calc (Psi.D q (N + 1) : ℝ)
        = (Psi.D q (N + 1) : ℝ) * (((1 / 2 : ℝ) ^ n) * (2 : ℝ) ^ n) := by rw [h9, mul_one]
      _ = ((Psi.D q (N + 1) : ℝ) * (2 : ℝ) ^ n) * (1 / 2 : ℝ) ^ n := by ring
      _ ≤ (Psi.D q (n + (N + 1)) : ℝ) * (1 / 2 : ℝ) ^ n :=
          mul_le_mul_of_nonneg_right hge' (by positivity)
      _ = (1 / 2 : ℝ) ^ n * (Psi.D q (n + (N + 1)) : ℝ) := by ring
  have hgsum : Summable fun n : ℕ => (1 / (Psi.D q (N + 1) : ℝ)) * (1 / 2 : ℝ) ^ n :=
    summable_geometric_two.mul_left _
  have htsum_bound : ∑' n : ℕ, Psi.f q (n + (N + 1)) ≤ 2 / (Psi.D q (N + 1) : ℝ) := by
    have h1 : ∑' n : ℕ, Psi.f q (n + (N + 1))
        ≤ ∑' n : ℕ, (1 / (Psi.D q (N + 1) : ℝ)) * (1 / 2 : ℝ) ^ n :=
      Summable.tsum_le_tsum hbound ((summable_nat_add_iff _).mpr (Psi.summable_f hq)) hgsum
    rw [tsum_mul_left, tsum_geometric_two] at h1
    calc ∑' n : ℕ, Psi.f q (n + (N + 1))
        ≤ (1 / (Psi.D q (N + 1) : ℝ)) * 2 := h1
      _ = 2 / (Psi.D q (N + 1) : ℝ) := by ring
  have htail_pos : 0 < ∑' n : ℕ, Psi.f q (n + (N + 1)) :=
    Summable.tsum_pos ((summable_nat_add_iff _).mpr (Psi.summable_f hq))
      (fun n => (Psi.f_pos hq _).le) 0 (Psi.f_pos hq _)
  -- assemble
  have h1 : 0 < (∑' n : ℕ, Psi.f q n) - (P : ℝ) / (Psi.D q N : ℝ) := by
    rw [← hS, ← htail]; exact htail_pos
  have h2 : (∑' n : ℕ, Psi.f q n) - (P : ℝ) / (Psi.D q N : ℝ) ≤ 2 / (Psi.D q (N + 1) : ℝ) := by
    rw [← hS, ← htail]; exact htsum_bound
  rw [hx''] at h1 h2
  have hB : (0 : ℝ) < (b' : ℝ) := hbR
  have hsub : (a' : ℝ) / (b' : ℝ) - (P : ℝ) / (Psi.D q N : ℝ)
      = ((a' : ℝ) * (Psi.D q N : ℝ) - (b' : ℝ) * (P : ℝ)) / ((b' : ℝ) * (Psi.D q N : ℝ)) :=
    div_sub_div _ _ (ne_of_gt hB) (ne_of_gt (hD0 N))
  have hdiff : (0 : ℝ) < (a' : ℝ) * (Psi.D q N : ℝ) - (b' : ℝ) * (P : ℝ) := by
    rw [hsub] at h1
    rcases div_pos_iff.mp h1 with ⟨h, _⟩ | ⟨h, hc⟩
    · exact h
    · have hc' : (0 : ℝ) < (b' : ℝ) * (Psi.D q N : ℝ) := mul_pos hB (hD0 N)
      linarith
  have hz : (0 : ℤ) < a' * (Psi.D q N : ℤ) - b' * (P : ℤ) := by exact_mod_cast hdiff
  have hint : (1 : ℝ) ≤ (a' : ℝ) * (Psi.D q N : ℝ) - (b' : ℝ) * (P : ℝ) := by
    have h1z : (1 : ℤ) ≤ a' * (Psi.D q N : ℤ) - b' * (P : ℤ) := by omega
    exact_mod_cast h1z
  have hlower : (1 : ℝ) / ((b' : ℝ) * (Psi.D q N : ℝ))
      ≤ (a' : ℝ) / (b' : ℝ) - (P : ℝ) / (Psi.D q N : ℝ) := by
    rw [hsub, div_le_div_iff₀ (mul_pos hB (hD0 N)) (mul_pos hB (hD0 N))]
    exact mul_le_mul_of_nonneg_right hint (mul_pos hB (hD0 N)).le
  have hupper : (a' : ℝ) / (b' : ℝ) - (P : ℝ) / (Psi.D q N : ℝ)
      < 1 / ((b' : ℝ) * (Psi.D q N : ℝ)) := by
    refine lt_of_le_of_lt h2 ?_
    rw [div_lt_div_iff₀ (hD0 (N + 1)) (mul_pos hB (hD0 N)), one_mul]
    nlinarith [hbig]
  exact absurd (hlower.trans_lt hupper) (lt_irrefl _)

