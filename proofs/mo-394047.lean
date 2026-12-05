import OMAStatements.S_mo_394047

open BoundedContinuousFunction

-- Kuratowski-type embedding into X →ᵇ ℝ, recentred at the midpoint of a and b: f a + f b = 0 and f x x < 0.
theorem OMA.solution : type_of% @OMA.S_mo_394047.main := fun X _ _ => by
  classical
  obtain ⟨a, b, hab⟩ := exists_pair_ne X
  let f x := ofNormedAddCommGroup (fun z => dist x z - (dist a z + dist b z) / 2) (by fun_prop) ((dist x a + dist x b) / 2) fun z => abs_le.2 ⟨by linarith [dist_triangle_left a z x, dist_triangle_left b z x], by linarith [dist_triangle x a z, dist_triangle x b z]⟩
  exact ⟨_, _, _, f, Isometry.of_dist_eq fun x y => ((dist_le dist_nonneg).2 fun z => by simp [f, dist_dist_dist_le_left]).antisymm (le_trans (by simp [f]) (dist_coe_le_dist y)), fun ⟨x, hx⟩ => by have := congr($hx x); simp [f] at this; linarith [dist_triangle_right a b x, dist_pos.2 hab], not_linearIndependent_iff.2 ⟨{a, b}, 1, by ext; simp [hab, f]; ring, a, by simp⟩⟩
