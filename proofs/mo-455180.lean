import OMAStatements.S_mo_455180

open Finset

private theorem sum_pow_lt {p : ℕ} [Fact p.Prime] {i : ℕ} (hi : i < p - 1) :
    ∑ x : ZMod p, x ^ i = 0 := by
  have h : i < Fintype.card (ZMod p) - 1 := by rw [ZMod.card]; exact hi
  exact FiniteField.sum_pow_lt_card_sub_one _ i h

private theorem sum_pow_card_sub_one {p : ℕ} [Fact p.Prime] (hp : 3 ≤ p) :
    ∑ x : ZMod p, x ^ (p - 1) = -1 := by
  have h0 : (0 : ZMod p) ^ (p - 1) = 0 := zero_pow (by omega)
  rw [← Finset.sum_sdiff (Finset.subset_univ ({0} : Finset (ZMod p))), Finset.sum_singleton,
    h0, add_zero]
  have h1 : ∀ x ∈ (univ : Finset (ZMod p)) \ {0}, x ^ (p - 1) = 1 := by
    intro x hx
    refine ZMod.pow_card_sub_one_eq_one ?_
    intro hx0
    exact (Finset.mem_sdiff.mp hx).2 (by simp [hx0])
  rw [Finset.sum_congr rfl h1, Finset.sum_const]
  have hc : #((univ : Finset (ZMod p)) \ {0}) = p - 1 := by
    rw [Finset.card_sdiff, Finset.card_univ, ZMod.card, Finset.inter_univ, Finset.card_singleton]
  rw [hc]
  have h1p : 1 ≤ p := by omega
  simp [nsmul_eq_mul, Nat.cast_sub h1p]

theorem OMA.solution : type_of% @OMA.S_mo_455180.main := by
  intro p _
  have hp : p.Prime := Fact.out
  have hp1 : 1 < p := hp.one_lt
  constructor
  · intro h
    by_contra hp2
    have hodd : Odd p := (hp.eq_two_or_odd'.resolve_left hp2)
    rcases hodd with ⟨k, hk⟩
    have hp3 : 3 ≤ p := by omega
    obtain ⟨q, hqsurj, hqeq⟩ := h
    have h2ne : (2 : ZMod p) ≠ 0 := by
      intro h2
      have hd : p ∣ 2 := (CharP.cast_eq_zero_iff (ZMod p) p 2).mp h2
      have := Nat.le_of_dvd (by norm_num) hd
      omega
    have hbij : Function.Bijective q := hqsurj.bijective_of_finite
    set m := (p - 1) / 2 with hm
    have h2m : 2 * m = p - 1 := by rw [hm]; omega
    have hmlt : m < p - 1 := by rw [hm]; omega
    have hLHS : ∑ t : ZMod p, (q (2 * t)) ^ m = 0 := by
      have hb2 : Function.Bijective (fun t : ZMod p => q (2 * t)) :=
        hbij.comp (mulLeft_bijective₀ 2 h2ne)
      rw [hb2.sum_comp (fun x => x ^ m)]
      exact sum_pow_lt hmlt
    have hlink : ∑ t : ZMod p, (q (2 * t)) ^ m = ∑ t : ZMod p, (2 * q t ^ 2 - 1) ^ m :=
      Finset.sum_congr rfl fun t _ => by rw [hqeq t]
    have hre : ∑ t : ZMod p, (2 * q t ^ 2 - 1) ^ m = ∑ x : ZMod p, (2 * x ^ 2 - 1) ^ m :=
      hbij.sum_comp (fun x => (2 * x ^ 2 - 1) ^ m)
    have hexp : ∀ x : ZMod p, (2 * x ^ 2 - 1) ^ m
        = ∑ j ∈ Finset.range (m + 1), (-1) ^ (j + m) * (2 * x ^ 2) ^ j * 1 ^ (m - j) * (m.choose j : ZMod p) :=
      fun x => sub_pow _ _ _
    have hterm : ∀ (j : ℕ) (x : ZMod p),
        (-1) ^ (j + m) * (2 * x ^ 2) ^ j * 1 ^ (m - j) * (m.choose j : ZMod p)
          = ((-1) ^ (j + m) * 2 ^ j * (m.choose j : ZMod p)) * x ^ (2 * j) := by
      intro j x
      rw [one_pow, mul_one, mul_pow, pow_mul]
      ring
    have hsum : ∑ x : ZMod p, (2 * x ^ 2 - 1) ^ m = -(2 ^ m : ZMod p) := by
      simp only [hexp]
      rw [Finset.sum_comm]
      have h2 : ∀ j ∈ Finset.range (m + 1),
          ∑ x : ZMod p, (-1) ^ (j + m) * (2 * x ^ 2) ^ j * 1 ^ (m - j) * (m.choose j : ZMod p)
            = ((-1) ^ (j + m) * 2 ^ j * (m.choose j : ZMod p)) * ∑ x : ZMod p, x ^ (2 * j) := by
        intro j _
        rw [Finset.sum_congr rfl (fun x _ => hterm j x), Finset.mul_sum]
      rw [Finset.sum_congr rfl h2, Finset.range_add_one, Finset.sum_insert (by simp)]
      have hrest : ∑ j ∈ Finset.range m,
          ((-1) ^ (j + m) * 2 ^ j * (m.choose j : ZMod p)) * ∑ x : ZMod p, x ^ (2 * j) = 0 := by
        refine Finset.sum_eq_zero fun j hj => by
          rw [Finset.mem_range] at hj
          rw [sum_pow_lt (i := 2 * j) (by omega), mul_zero]
      rw [hrest, add_zero]
      have hSm : ∑ x : ZMod p, x ^ (2 * m) = -1 := by rw [h2m]; exact sum_pow_card_sub_one hp3
      rw [Nat.choose_self, Nat.cast_one, hSm]
      rw [show m + m = 2 * m by omega, pow_mul, neg_one_sq, one_pow]
      ring
    have hfin : (2 : ZMod p) ^ m = 0 := by
      have h0 : (0 : ZMod p) = -(2 ^ m) := hLHS.symm.trans (hlink.trans (hre.trans hsum))
      exact neg_eq_zero.mp h0.symm
    exact (pow_ne_zero m h2ne) hfin
  · intro hp2
    subst hp2
    refine ⟨fun t => 1 - t, ?_, ?_⟩
    · intro y
      exact ⟨1 - y, by simp⟩
    · intro t
      have h2 : (2 : ZMod 2) = 0 := ZMod.natCast_self 2
      rw [h2]
      simp only [zero_mul, zero_sub, sub_zero]
      exact CharTwo.neg_eq 1
