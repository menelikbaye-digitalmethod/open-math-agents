import OMAReductions.R_Erdos414_erdos_414_R2
import Mathlib
open Function Erdos414 in
theorem OMA.solution : OMA.R_Erdos414_erdos_414_R2.H1 := by
  intro H
  have t (i x) (hx : 0 < x) : (fun x : ℕ => x + ∏ p ∈ x.primeFactors, (x.factorization p + 1))^[i] x = h^[i] x := by
    induction i generalizing x with
    | zero => rfl
    | succ i ih => rw [iterate_succ_apply, iterate_succ_apply, ← ih _ (by unfold h; omega)]; simp [h, Nat.card_divisors hx.ne']
  have T {x y z i j k l} (e : h^[i] x = h^[j] y) (e' : h^[k] y = h^[l] z) : ∃ a b, h^[a] x = h^[b] z :=
    ⟨k + i, j + l, by rw [iterate_add_apply, e, ← iterate_add_apply, add_comm k j, iterate_add_apply, e', ← iterate_add_apply]⟩
  have k (n) : 0 < n → ∃ i j, h^[i] n = h^[j] 1 := by
    refine Nat.strong_induction_on n fun n ih hn => ?_
    obtain rfl | g : n = 1 ∨ 2 ≤ n := by omega
    · exact ⟨0, 0, rfl⟩
    obtain ⟨m, hm, hmn, i, j, e⟩ := H n g
    obtain ⟨a, b, e'⟩ := ih m hmn hm
    exact T (by rwa [t i n hn, t j m hm] at e) e'
  exact fun m hm n hn => let ⟨a, b, e⟩ := k m hm; let ⟨c, d, e'⟩ := k n hn; T e e'.symm
