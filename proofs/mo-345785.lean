import OMAStatements.S_mo_345785

theorem OMA.solution : type_of% @OMA.S_mo_345785.main := by
  intro E _ _ a b R h
  have key : ‖(2 : ℝ)‖⁻¹ * dist a b = dist a b / 2 := by
    rw [show ‖(2 : ℝ)‖ = 2 from by norm_num, inv_mul_eq_div]
  have hd : dist a b / 2 ≤ R := by linarith
  have hma : dist (midpoint ℝ a b) a ≤ R := by
    rw [dist_midpoint_left, key]; exact hd
  have hmb : dist (midpoint ℝ a b) b ≤ R := by
    rw [dist_midpoint_right, key]; exact hd
  refine ⟨⟨Metric.mem_closedBall.mpr hma, Metric.mem_closedBall.mpr hmb⟩, ?_⟩
  intro x hx
  rw [Metric.mem_closedBall] at hx
  refine ⟨Metric.mem_closedBall.mpr ?_, Metric.mem_closedBall.mpr ?_⟩
  · calc dist x a ≤ dist x (midpoint ℝ a b) + dist (midpoint ℝ a b) a := dist_triangle _ _ _
      _ ≤ (R - dist a b / 2) + dist a b / 2 := by
          rw [dist_midpoint_left, key]; exact add_le_add hx (le_refl _)
      _ = R := by ring
  · calc dist x b ≤ dist x (midpoint ℝ a b) + dist (midpoint ℝ a b) b := dist_triangle _ _ _
      _ ≤ (R - dist a b / 2) + dist a b / 2 := by
          rw [dist_midpoint_right, key]; exact add_le_add hx (le_refl _)
      _ = R := by ring
