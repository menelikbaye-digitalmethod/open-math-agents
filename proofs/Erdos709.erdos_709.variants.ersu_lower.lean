import FormalConjectures.ErdosProblems.«709»

/-! Take c = 1/2, x = √(log n), k the integer part of x - 1; then (k+2)^(k+1) ≤ n since
log (k+2) ≤ k+1 ≤ x. Put a(t) = (k n + t + 1) n! + 1 and test c < k on the set {a(t) : t < n}.
For a word v of k+1 digits in base k+2 let s(v) < n be its value and S(v) = n! ∑ i vᵢ (k+2)^i.
By the Chinese remainder theorem choose X ≡ S(v) mod a(s(v)) for every word v. A multiple of a(s(v))
in the window after X is X - S(v) + j a(s(v)) with j ≤ k, and j s(v) n! - S(v) does not see digit j.
There are (k+1)(k+2)^k < (k+2)^(k+1) pairs (j, remaining digits), so two words share a multiple.

Reused from the incumbent (module `DistinctWindow`, which names no author): words as functions
Fin (k+1) → Fin (k+2) coded by `finFunctionFinEquiv`; the weight ∑ i vᵢ (k+2)^i, with digit j
cancelled at time j; moduli (T + slope)D + 1 with D a factorial, coprime by `Nat.coprime_mul_succ`;
the finite Chinese remainder theorem; the layers of the window; the key (layer, remaining digits)
through `Fin.succAbove` and its count; admissibility of c = n by putting the multiples in disjoint
blocks with `exists_multiple_in_window`; exponent 1/2, the square root, and k as a floor.
Adapted from our own proof of the sibling `van_doorn_lower` (itself derived from the same
construction): the block argument with list indices, the residue placed without subtraction, the
full range of n moduli so that no padding is needed, and the wlog form of coprimality.
New here: log (k+2) ≤ k+1 replaces the route through log n / log log n; n! is inside the weight; the window length is k times the largest modulus a(n), so no factor 2 is lost;
the cancellation is one use of `Fin.sum_univ_succAbove`. -/
open Nat hiding log
open Finset Filter Erdos709 Real

theorem OMA.solution : type_of% @Erdos709.erdos_709.variants.ersu_lower := by
  refine ⟨1/2, by simp, .of_bound 2 ?_⟩
  filter_upwards [((tendsto_sqrt_atTop.comp tendsto_log_atTop).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 4, eventually_gt_atTop 0] with n h hn
  rw [← sqrt_eq_rpow, norm_of_nonneg (by simp)]
  change 4 ≤ √(log n) at h
  obtain ⟨k, m, p⟩ : ∃ k : ℕ, k ≤ √(log n) - 1 ∧ √(log n) - 1 < k + 1 := ⟨_, floor_le (by linarith), lt_floor_add_one _⟩
  have hq : (k+2)^(k+1) ≤ n := by
    rify
    rw [pow_le_iff_le_log (by positivity) (by simpa)]
    push_cast
    nlinarith [log_le_sub_one_of_pos (by positivity : (0:ℝ) < k+2), sq_sqrt (log_natCast_nonneg n)]
  suffices k ≤ f n by linarith [le_norm_self (f n)]
  refine le_csInf ⟨n, fun A c z s l t => ?_⟩ fun c hc => not_lt.1 fun hs => ?_
  · choose! g hg hd using fun x (hx : x ∈ A) => exists_multiple_in_window x _ (s + A.toList.idxOf x * A.sup id) (by grind) (le_sup (f := id) hx)
    simp [window] at hg
    refine ⟨g, fun x hx y hy e => (List.idxOf_inj (mem_toList.2 hx)).1 (by_contra fun h => ?_), fun x hx => ⟨?_, hd x hx⟩⟩
    · cases lt_or_gt_of_ne h <;> nlinarith [hg x hx, hg y hy]
    have := List.idxOf_lt_length_of_mem (mem_toList.2 hx)
    rw [length_toList, c] at this
    norm_cast at t
    simp [window]
    constructor <;> nlinarith [hg x hx]
  let s (v : Fin (k+1) → Fin (k+2)) := (finFunctionFinEquiv v).val
  let S (v : Fin (k+1) → Fin (k+2)) := ∑ i, n ! * (i.val * (v i * (k+2)^i.val))
  have hl v : s v < n := (finFunctionFinEquiv v).2.trans_le hq
  have is : s.Injective := Fin.val_injective.comp finFunctionFinEquiv.injective
  let a v := (k*n+v+1)*n !+1
  have ha : a.Injective := fun v w e => by simpa [a, factorial_ne_zero] using e
  obtain ⟨X, hX⟩ := chineseRemainderOfFinset S (a <| s ·) univ (fun _ _ => succ_ne_zero _) fun v x w y h => by
    wlog i : s v < s w generalizing v w
    · exact (this w y v x h.symm (by grind [is.ne h])).symm
    exact coprime_mul_succ (dvd_factorial (by omega) (by grind))
  obtain ⟨g, gi, hg⟩ := hc ((range n).image a) (by simp [Finset.card_image_of_injective _ ha]) (forall_mem_image.2 fun v _ => Nat.lt_add_of_pos_left (by positivity)) X (k * a n) (by
    push_cast
    gcongr
    simp +contextual [a, factorial_pos, le_of_lt])
  simp [window] at hg
  have l v : ∃ m : Fin (k+1), g (a (s v)) + S v = X + a (s v) * m := by
    obtain ⟨o, t, ht⟩ := hg _ (hl v)
    have b : S v ≤ n ! * (k * s v) := by
      simp only [S, s, finFunctionFinEquiv_apply, mul_sum]
      gcongr
      omega
    obtain ⟨j, i⟩ := (modEq_iff_exists_eq_add (by omega)).1 ((hX v (by simp)).trans (by simp [ModEq, ht] : _ ≡ g (a (s v)) + S v [MOD a (s v)]))
    refine ⟨⟨j, Nat.lt_of_mul_lt_mul_left (a := a (s v)) ?_⟩, i⟩
    dsimp only [a] at *
    nlinarith
  choose J hJ using l
  obtain ⟨v, w, ne, e⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun v => (J v, fun l => v ((J v).succAbove l))) (by simp [Nat.pow_succ'])
  injection e with e r
  have y := hJ w
  have x := hJ v
  rw [← e] at r y
  refine ne (is (ha (gi (by simp [ha.eq_iff, hl]) (by simp [ha.eq_iff, hl]) ?_)))
  simp only [S, s, a, finFunctionFinEquiv_apply, Fin.sum_univ_succAbove _ (J v), congrFun r] at x y ⊢
  linarith
