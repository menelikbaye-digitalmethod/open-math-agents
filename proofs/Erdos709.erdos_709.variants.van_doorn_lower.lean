import FormalConjectures.ErdosProblems.«709»

/-! Let q = 4k with q^k ≤ n and D = n!. The n moduli a(v) = (kn + v)D + 1, for v < n, are pairwise
coprime and lie within a factor 2 of each other. By the Chinese remainder theorem choose X with
X ≡ D * S(v) mod a(v), where S(v) is the sum over i < k of q^i * (v / q^i). A multiple of a(v) in the
window after X is X - D * S(v) + (j+1) * a(v) for some j < k, and (j+1) * v - S(v) depends only on
v % q^j and v / q^(j+1). Counting these pairs forces two moduli to share a multiple, so f n ≥ k/2;
take k to be the integer part of log n / log log n.

Reused from the incumbent digit construction (module `DistinctWindow`, which names no author):
moduli (T + slope)D + 1 with D a factorial, coprime by `Nat.coprime_mul_succ`; the finite Chinese
remainder theorem to place the window; a window of k layers, with one base-q digit invisible in each
layer, and the count of (layer, remaining digits); admissibility of c = n by putting the multiples in
disjoint blocks with `exists_multiple_in_window`; the final choice of k as a floor, and the constant 4.
New here: v itself is the slope and the weight is a sum of truncations, so there is no digit encoding,
no padding of the set to size n and no separate lemmas; the residue is placed without subtraction; a
crude count by division replaces the exact one; indices in the list of A give the blocks. -/
open Nat hiding log
open Finset Filter Asymptotics Erdos709 Real

theorem OMA.solution : type_of% @Erdos709.erdos_709.variants.van_doorn_lower := by
  refine .of_bound 4 ?_
  filter_upwards [((tendsto_log_atTop.comp tendsto_log_atTop).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 8, eventually_gt_atTop 0] with n h hn
  change 8 ≤ log (log n) at h
  have hx := (one_le_div (by linarith)).2 (log_le_self (log_natCast_nonneg n))
  set x := log n / log (log n)
  rw [norm_of_nonneg (by linarith)]
  have p := lt_floor_add_one x
  have m := (le_div_iff₀ (by linarith)).1 (floor_le (by linarith : 0 ≤ x))
  have k1 := floor_pos.2 hx
  generalize ⌊x⌋₊ = k at *
  have k2 : (1:ℝ) ≤ k := mod_cast k1
  have hq : (4*k)^k ≤ n := by
    rify
    refine (pow_le_iff_le_log (by linarith) (by simpa)).2 (le_trans ?_ m)
    gcongr
    nlinarith
  suffices (k:ℝ)/2 ≤ f n by linarith [le_norm_self (f n)]
  refine le_csInf ⟨n, fun A c z s l t => ?_⟩ fun c hc => not_lt.1 fun hs => ?_
  · choose! g hg hd using fun x (hx : x ∈ A) => exists_multiple_in_window x _ (s + A.toList.idxOf x * A.sup id) (by grind) (le_sup (f := id) hx)
    simp [window] at hg
    refine ⟨g, fun x hx y hy e => (List.idxOf_inj (mem_toList.2 hx)).1 (by_contra fun h => ?_), fun x hx => ⟨?_, hd x hx⟩⟩
    · cases lt_or_gt_of_ne h <;> nlinarith [hg x hx, hg y hy]
    · have := List.idxOf_lt_length_of_mem (mem_toList.2 hx)
      rw [length_toList, c] at this
      have : n * A.sup id ≤ l := mod_cast t
      simp [window]
      constructor <;> nlinarith [hg x hx]
  generalize e : 4*k = q at hq
  have q0 : 0 < q := by omega
  let S v := ∑ i ∈ range k, q^i * (v/q^i)
  have hD := n.factorial_pos
  set D := (n !)
  let a v := (k*n+v)*D+1
  have ha : a.Injective := fun v w e => by simpa [a, hD.ne'] using e
  obtain ⟨X, hX⟩ := chineseRemainderOfFinset (D * S ·) a (range n) (fun _ _ => succ_ne_zero _) fun v hv w hw h => by
    wlog i : v < w generalizing v w
    · exact (this w hw v hv h.symm (by omega)).symm
    exact coprime_mul_succ (dvd_factorial (by omega) (by grind))
  obtain ⟨g, gi, hg⟩ := hc ((range n).image a) (by simp [card_image_of_injective _ ha]) (forall_mem_image.2 fun v _ => succ_le_succ (by positivity : 0 < (k*n+v)*D)) X (k*(k*n*D+1)) (by
    have : ((range n).image a).sup id ≤ 2*(k*n*D+1) := Finset.sup_le (forall_mem_image.2 fun v hv => by
      dsimp [a]
      nlinarith [Nat.mul_le_mul_right D (Nat.mul_le_mul k1 (mem_range_le hv))])
    rify at this
    push_cast
    nlinarith [mul_le_mul hs.le this (by positivity) (by positivity)])
  simp [window] at hg
  have l v (hv : v ∈ range n) : ∃ m < k, g (a v) + D * S v = X + a v * (m+1) := by
    obtain ⟨o, t, ht⟩ := hg v (mem_range.1 hv)
    have s : D * S v ≤ D * (k*n) := Nat.mul_le_mul_left _ (by simpa [S] using sum_le_card_nsmul (range k) _ n fun i _ => (Nat.mul_div_le v (q^i)).trans (mem_range_le hv))
    obtain ⟨_ | j, hj⟩ := (modEq_iff_dvd' (by omega)).1 ((hX v hv).trans (by simp [ModEq, ht] : _ ≡ g (a v) + D * S v [MOD a v]))
    · omega
    have i : g (a v) + D * S v = X + a v * (j+1) := by omega
    refine ⟨j, by_contra fun hk => ?_, i⟩
    nlinarith [Nat.mul_le_mul (by dsimp [a]; nlinarith : k*n*D+1 ≤ a v) (by omega : k+1 ≤ j+1)]
  choose! J hJ hl using l
  obtain ⟨v, hv, w, hw, ne, e⟩ := exists_ne_map_eq_of_card_lt_of_maps_to (s := range n) (t := (range k).sigma fun m => range (q^m) ×ˢ range (n/q^m/q+1)) (f := fun v => ⟨J v, v % q^J v, v/q^J v/q⟩) (by
    rw [Finset.card_sigma]
    refine (sum_le_card_nsmul _ _ (2*n/q) fun m hm => (le_div_iff_mul_le q0).2 ?_).trans_lt ?_
    · simp only [card_product, card_range]
      have : q^m*q ≤ n := (Nat.pow_le_pow_right q0 (mem_range.1 hm)).trans hq
      nlinarith [Nat.mul_le_mul_left (q^m) ((n/q^m).div_mul_le_self q), n.mul_div_le (q^m)]
    simp
    nlinarith [(2*n).mul_div_le q]) fun v hv => by
      simp [hJ v hv, mod_lt, q0, Nat.div_le_div_right, (mem_range_le hv)]
  simp at e
  obtain ⟨e, r, u⟩ := e
  have y := hl w hw
  rw [← e] at r u y
  have ⟨d, hd⟩ := Nat.exists_eq_add_of_lt (hJ v hv)
  have i x : S x + ∑ i ∈ range (J v+1), x % q^J v % q^i = (J v+1)*x + ∑ i ∈ range d, q^(J v+1+i) * (x/q^J v/q/q^i) := by
    dsimp only [S]
    rw [hd, add_right_comm, sum_range_add, add_right_comm, ← sum_add_distrib]
    congr 1
    · exact (sum_eq_card_nsmul fun i hi => by rw [mod_mod_of_dvd _ (pow_dvd_pow _ (by grind)), div_add_mod]).trans (by simp)
    · simp [Nat.div_div_eq_div_mul, pow_add]
  have := congrArg (D * ·) (by linarith [i w, r ▸ u ▸ i v] : S v + (J v+1)*w = S w + (J v+1)*v)
  have x := hl v hv
  refine ne (ha (gi (mem_image_of_mem a hv) (mem_image_of_mem a hw) ?_))
  dsimp only [a] at *
  linarith
