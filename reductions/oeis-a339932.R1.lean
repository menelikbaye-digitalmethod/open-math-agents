import OMAStatements.S_oeis_a339932

/-!
# One-sided jump records in Cestnik's quadratic-lag sequence

Following the parents of a term decreases its height by one at each step.
The finite cubic inequalities bound the height using only one side of the
single-step increments. The drift estimates recover the opposite envelope.
The target is equivalent to either one-sided bound.

For the official two steps, only new positive jump records are relevant.
On a record the parent's lookup either moves backward or skips forward by
at least two positions. A repeated or a single-step forward lookup cannot
create a record. H1 controls old height drops across the backward intervals,
and H2 controls old height rises across the forward intervals.

Source: Rok Cestnik, OEIS A339932 (2020).
-/
namespace OMA.R_oeis_a339932_R1

open OMA.S_oeis_a339932 Filter Topology Asymptotics

/-- Control old height drops when the lookup moves backwards on a new record. -/
def H1 : Prop :=
  let p (t : ℕ) := max 1 (t-5-a (t-1)^2)
  let jump (t : ℕ) := a t-a (t-1)
  ∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℕ in atTop,
    (2 ≤ t ∧ ∀ s, 2 ≤ s → s < t → jump s < jump t) →
    p t < p (t-1) →
    (a (p t):ℝ) ≤ (a (p (t-1)):ℝ) + ε*(3*(t:ℝ))^((1:ℝ)/3)

/-- Control old height rises when the lookup skips forward on a new record. -/
def H2 : Prop :=
  let p (t : ℕ) := max 1 (t-5-a (t-1)^2)
  let jump (t : ℕ) := a t-a (t-1)
  ∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℕ in atTop,
    (2 ≤ t ∧ ∀ s, 2 ≤ s → s < t → jump s < jump t) →
    p (t-1)+1 < p t →
    (a (p t):ℝ) ≤ (a (p (t-1)):ℝ) + ε*(3*(t:ℝ))^((1:ℝ)/3)

end OMA.R_oeis_a339932_R1

namespace OMA.R_oeis_a339932_R1
open OMA.S_oeis_a339932 Filter Topology Asymptotics

/- Either ordinary one-sided jump bound gives the conjecture. The two record
conditions are jointly necessary and sufficient. -/
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
theorem jump_criteria :
    ((type_of% @OMA.S_oeis_a339932.main) ↔ (∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℕ in atTop,
        (a t:ℝ) ≤ (a (t-1):ℝ) + ε*(3*(t:ℝ))^((1:ℝ)/3))) ∧
    ((type_of% @OMA.S_oeis_a339932.main) ↔ (∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℕ in atTop,
        (a (t-1):ℝ) ≤ (a t:ℝ) + ε*(3*(t:ℝ))^((1:ℝ)/3))) ∧
    ((type_of% @OMA.S_oeis_a339932.main) ↔ H1 ∧ H2) := by
  have tlen (k : ℕ) : (table k).length = k+5 := by
    induction k with
    | zero => rfl
    | succ k ih => simp [table, extend, ih, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

  have stable (k d i : ℕ) (hi : i < k+5) :
      (table (k+d)).getD i 0 = (table k).getD i 0 := by
    induction d with
    | zero => rfl
    | succ d ih =>
      change ((table (k+d))++[_]).getD i 0 = _
      rw [List.getD_append _ _ _ _ (by rw [tlen]; omega)]
      exact ih

  have read_cell (k i : ℕ) (hi : i < k+5) : (table k).getD i 0 = a (i+1) := by
    unfold a
    rw [Nat.add_sub_cancel, ← stable k (i+1) i hi, Nat.add_comm k (i+1)]
    exact stable (i+1) k i (by omega)

  have initial {t : ℕ} (ht : 1 ≤ t) (h : t ≤ 5) : a t = 0 := by
    interval_cases t <;> rfl

  let parent (t : ℕ) := max 1 (t-5-a (t-1)^2)

  have parent_pos (t : ℕ) : 0 < parent t := lt_of_lt_of_le (by decide : 0 < 1) (le_max_left ..)

  have parent_lt {t : ℕ} (ht : 6 ≤ t) : parent t < t := by unfold parent; omega

  have recurrence {t : ℕ} (ht : 6 ≤ t) : a t = a (parent t)+1 := by
    let k := t-6
    have e : t=k+6 := by dsimp [k]; omega
    have hc := read_cell (k+1) (k+5) (by omega)
    rw [show k+5+1=t by omega] at hc
    rw [← hc]
    change ((table k)++[_]).getD (k+5) 0 = _
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [tlen]), tlen]
    simp only [Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
    have ha : (table k).getLastD 0 = a (t-1) := by
      rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, ← List.getD_eq_getElem?_getD, tlen, read_cell k _ (by omega)]
      congr 1; omega
    rw [ha]
    rw [read_cell k _ (by omega)]
    unfold parent
    congr 2
    omega

  have edge_bound {t : ℕ} (_ht : 6 ≤ t) : t ≤ parent t + (5+a (t-1)^2) := by
    unfold parent
    omega

  have upper_cube (n D : ℕ) (hn : 0 < n)
      (hD : ∀ t, 2 ≤ t → t ≤ n → a t ≤ a (t-1)+D) :
      (a n-D)^3 ≤ 3*n := by
    have aux : ∀ t, 0 < t → t ≤ n → (a t-D)^3 ≤ 3*t := by
      intro t
      induction t using Nat.strong_induction_on with
      | h t ih =>
        intro hp hb
        by_cases small : t ≤ 5
        · simp [initial hp small]
        have ht : 6 ≤ t := by omega
        have hfirst := hD 6 (by decide) (by omega)
        change a 6 ≤ a 5+D at hfirst
        have hz : a 5 = 0 := rfl
        have ho : a 6 = 1 := rfl
        have hDpos : 1 ≤ D := by omega
        by_cases trivial_bound : a t ≤ D
        · simp [Nat.sub_eq_zero_of_le trivial_bound]
        have hr := recurrence ht
        have hpos : 0 < a (parent t) := by omega
        have hpar := parent_lt ht
        have hparpos := parent_pos t
        have hbase : 5 < parent t := by
          by_contra! h
          have hz' := initial hparpos h
          omega
        have hlen : t = parent t + (5+a (t-1)^2) := by
          unfold parent at hbase ⊢; omega
        have hdiff := hD t (by omega) hb
        have ih' := ih (parent t) hpar hparpos (by omega)
        let q := a (parent t)-D
        have he : a t-D=q+1 := by dsimp [q]; omega
        have hw : q+1 ≤ a (t-1) := by omega
        have hw2 := Nat.pow_le_pow_left hw 2
        rw [he]
        change q^3 ≤ 3*parent t at ih'
        nlinarith
    exact aux n hn le_rfl

  have lower_cube (n D : ℕ) (hn : 0 < n)
      (hD : ∀ t, 2 ≤ t → t ≤ n → a (t-1) ≤ a t+D) :
      3*n ≤ (a n+D+3)^3 := by
    have aux : ∀ t, 0 < t → t ≤ n → 3*t ≤ (a t+D+3)^3 := by
      intro t
      induction t using Nat.strong_induction_on with
      | h t ih =>
        intro hp hb
        by_cases hs : t ≤ 5
        · have hpow := Nat.pow_le_pow_left (show 3 ≤ a t+D+3 by omega) 3
          norm_num at hpow
          omega
        have ht : 6 ≤ t := by omega
        have hpar := parent_lt ht
        have ih' := ih (parent t) hpar (parent_pos t) (by omega)
        have hlen := edge_bound ht
        have hd2 := Nat.pow_le_pow_left (hD t (by omega) hb) 2
        rw [recurrence ht] at hd2 ⊢
        let u := a (parent t)+D
        have e : a (parent t)+1+D = u+1 := by dsimp [u]; omega
        rw [e] at hd2 ⊢
        change 3*parent t ≤ (u+3)^3 at ih'
        calc
          3*t ≤ (u+3)^3+3*(5+(u+1)^2) := by omega
          _ ≤ (u+1+3)^3 := by nlinarith
    exact aux n hn le_rfl




  let scale (t : ℕ) : ℝ := (3*(t:ℝ))^((1:ℝ)/3)

  have scale_nonneg (t : ℕ) : 0 ≤ scale t := Real.rpow_nonneg (by positivity) _

  have scale_pos {t : ℕ} (ht : 0 < t) : 0 < scale t := Real.rpow_pos_of_pos (by positivity) _

  have scale_cube (t : ℕ) : scale t ^ 3 = 3*(t:ℝ) := by
    unfold scale
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num

  have scale_mono : Monotone scale := by
    intro i j hij
    apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
    exact_mod_cast Nat.mul_le_mul_left 3 hij

  have scale_top : Tendsto scale atTop atTop := by
    apply Filter.tendsto_atTop_atTop.mpr
    intro b
    obtain ⟨q,hq⟩ := exists_nat_gt ((max b 1)^3)
    refine ⟨q,fun n hn => ?_⟩
    have hle := scale_mono hn
    apply le_trans _ hle
    have hs := scale_cube q
    by_contra! hh
    have hlt : scale q < max b 1 := lt_of_lt_of_le hh (le_max_left ..)
    have hpow := pow_lt_pow_left₀ hlt (scale_nonneg q) (by decide : (3:ℕ) ≠ 0)
    have hq0 : 0 ≤ (q:ℝ) := by positivity
    nlinarith

  have telescope_upper {v : ℕ → ℝ} {d : ℝ}
      (h : ∀ᶠ t in atTop, v t ≤ v (parent t)+d) :
      ∃ C, ∀ t : ℕ, v t ≤ d*(a t:ℝ)+C := by
    obtain ⟨T,hT⟩ := Filter.eventually_atTop.mp h
    let f (t : ℕ) := v t-d*(a t:ℝ)
    let B := max T 6
    let K := (Finset.range (B+1)).sup' (by simp) f
    refine ⟨K, ?_⟩
    intro t
    induction t using Nat.strong_induction_on with
    | h t ih =>
      by_cases ht : t ≤ B
      · have hle : f t ≤ K := Finset.le_sup' f (Finset.mem_range.mpr (by omega))
        dsimp [f] at hle; linarith
      have h6 : 6≤t := by dsimp [B] at ht; omega
      have hs := hT t (by dsimp [B] at ht; omega)
      have hi := ih (parent t) (parent_lt h6)
      rw [recurrence h6, Nat.cast_add, Nat.cast_one]
      linarith

  have telescope_lower {v : ℕ → ℝ} {d : ℝ}
      (h : ∀ᶠ t in atTop, v (parent t)+d ≤ v t) :
      ∃ C, ∀ t : ℕ, d*(a t:ℝ) ≤ v t+C := by
    have hl : ∀ᶠ t in atTop, -v t ≤ -v (parent t)+(-d) := h.mono (fun t h => by linarith)
    obtain ⟨C,hC⟩ := telescope_upper (v:=fun t => -v t) (d:=-d) hl
    exact ⟨C,fun t => by specialize hC t; linarith⟩

  have lag_le (t : ℕ) : t ≤ parent t + (5 + a (t-1)^2) := by unfold parent; omega

  have upper_drift {b d : ℝ} (_hb : 0 ≤ b) (hd : b^2 < d)
      (h : ∀ᶠ t in atTop, (a (t-1):ℝ) ≤ b*scale t) :
      ∀ᶠ t in atTop, scale t ≤ scale (parent t)+d := by
    have hpos : 0 < d-b^2 := by linarith
    have hs := scale_top.eventually_ge_atTop ((d^2+5)/(d-b^2)+d+1)
    filter_upwards [h,hs] with t ht hc
    let u := scale t
    let w := scale (parent t)
    have hden : 0 ≤ (d^2+5)/(d-b^2) := by positivity
    have dpos : 0 < d := lt_of_le_of_lt (sq_nonneg _) hd
    have hu : d < u := by dsimp [u]; linarith
    have hu1 : 1 ≤ u := by dsimp [u]; linarith
    have hmul : d^2+5 ≤ (d-b^2)*u := by
      have hh : (d^2+5)/(d-b^2) ≤ u := by dsimp [u]; linarith
      exact (div_le_iff₀' hpos).mp hh
    have sqb := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ a (t-1)) ht 2
    have hl : (t:ℝ) ≤ (parent t:ℝ) + (5+(a (t-1):ℝ)^2) := by exact_mod_cast lag_le t
    have cu := scale_cube t
    have cw := scale_cube (parent t)
    change u^3 = _ at cu
    change w^3 = _ at cw
    change (a (t-1):ℝ)^2 ≤ (b*u)^2 at sqb
    by_contra! hbad
    change w+d < u at hbad
    have hw := scale_nonneg (parent t)
    have less := pow_lt_pow_left₀ (show w < u-d by linarith) hw (by decide : (3:ℕ) ≠ 0)
    nlinarith [mul_le_mul_of_nonneg_right hmul (show 0≤u by linarith),
      mul_nonneg (by norm_num : (0:ℝ) ≤ 5) (show 0≤u-1 by linarith),
      pow_nonneg dpos.le 3]

  have lower_drift {c : ℝ} (hc : 0≤c)
      (h : ∀ᶠ t in atTop, c*scale t ≤ (a (t-1):ℝ))
      (hgt : ∀ᶠ t in atTop, 1<a t) :
      ∀ᶠ t in atTop, scale (parent t)+c^2 ≤ scale t := by
    filter_upwards [h,hgt,Filter.eventually_ge_atTop 6] with t ht hg h6
    have hp := parent_pos t
    have hpar : 5 < parent t := by
      by_contra! hs
      have hz := initial hp hs
      rw [recurrence h6, hz] at hg
      omega
    have he : t = parent t + (5+a (t-1)^2) := by unfold parent at hpar ⊢; omega
    have he' : (t:ℝ) = (parent t:ℝ) + (5+(a (t-1):ℝ)^2) := by exact_mod_cast he
    let u := scale t
    let w := scale (parent t)
    have hsq := pow_le_pow_left₀ (mul_nonneg hc (scale_nonneg t)) ht 2
    change (c*u)^2 ≤ _ at hsq
    have Hu : u^3 = 3*(t:ℝ) := scale_cube _
    have Hw : w^3 = 3*(parent t:ℝ) := scale_cube _
    have hmu : w ≤ u := scale_mono (parent_lt h6).le
    have hu : 0<u := scale_pos (by omega)
    have hw : 0≤w := scale_nonneg _
    by_contra! fail
    change u < w+c^2 at fail
    have hmul := mul_lt_mul_of_pos_right (show u-w<c^2 by linarith) (sq_pos_of_pos hu)
    have hguard := mul_nonneg (sq_nonneg (u-w)) (show 0≤2*u+w by linarith)
    nlinarith

  have lower_from_neighbors {b d : ℝ} (hb : 0≤b) (hd : b^2<d)
      (h : ∀ᶠ t in atTop, (a (t-1):ℝ) ≤ b*scale t) :
      ∃ C, ∀ n : ℕ, scale n ≤ d*(a n:ℝ)+C :=
    telescope_upper (upper_drift hb hd h)

  have upper_from_neighbors {c : ℝ} (hc : 0≤c)
      (h : ∀ᶠ t in atTop, c*scale t ≤ (a (t-1):ℝ))
      (hgt : ∀ᶠ t in atTop, 1<a t) :
      ∃ C, ∀ n : ℕ, c^2*(a n:ℝ) ≤ scale n+C :=
    telescope_lower (lower_drift hc h hgt)




  let UpJumps : Prop := ∀ ε : ℝ, 0<ε →
    ∀ᶠ t : ℕ in atTop, (a t:ℝ) ≤ a (t-1)+ε*scale t

  let DownJumps : Prop := ∀ ε : ℝ, 0<ε →
    ∀ᶠ t : ℕ in atTop, (a (t-1):ℝ) ≤ a t+ε*scale t

  let Above : Prop := ∀ b : ℝ, 1<b → ∀ᶠ t : ℕ in atTop, (a t:ℝ) ≤ b*scale t
  let Below : Prop := ∀ c : ℝ, c<1 → ∀ᶠ t : ℕ in atTop, c*scale t ≤ (a t:ℝ)

  have absorb (c K : ℝ) (hc : 0<c) : ∀ᶠ n : ℕ in atTop, K ≤ c*scale n := by
    filter_upwards [scale_top.eventually_ge_atTop (K/c)] with n hn
    exact (div_le_iff₀' hc).mp hn

  have global_bound (f : ℕ → ℝ) (h : ∀ᶠ t in atTop, f t ≤ 0) :
      ∃ K : ℝ, 0 ≤ K ∧ ∀ t, f t ≤ K := by
    obtain ⟨T,hT⟩ := Filter.eventually_atTop.mp h
    let K := max 0 ((Finset.range (T+1)).sup' (by simp) f)
    refine ⟨K,le_max_left .., fun t => ?_⟩
    by_cases ht : T ≤ t
    · exact (hT _ ht).trans (le_max_left ..)
    · exact (Finset.le_sup' f (Finset.mem_range.mpr (by omega : t<T+1))).trans (le_max_right ..)

  have above_of_up (up : UpJumps) : Above := by
    intro b hb
    let e := (b-1)/2
    have he : 0<e := by dsimp [e]; linarith
    obtain ⟨K,hK,hG⟩ := global_bound (fun t => (a t:ℝ)-a (t-1)-e*scale t)
      ((up e he).mono <| fun t h => by linarith)
    filter_upwards [absorb e (K+1) he, eventually_ge_atTop 1] with n hsmall hn
    let D := ⌈e*scale n+K⌉₊
    have hceil : e*scale n+K ≤ (D:ℝ) := Nat.le_ceil _
    have hceil' : (D:ℝ) < e*scale n+K+1 := Nat.ceil_lt_add_one (add_nonneg (mul_nonneg he.le (scale_nonneg _)) hK)
    have hc := upper_cube n D hn (by
      intro t _ ht
      have hh := hG t
      have hm := mul_le_mul_of_nonneg_left (scale_mono ht) he.le
      exact_mod_cast (show (a t:ℝ) ≤ (a (t-1):ℝ)+D by linarith))
    have hreal : ((a n-D:ℕ):ℝ)^3 ≤ 3*(n:ℝ) := by exact_mod_cast hc
    have hu : ((a n-D:ℕ):ℝ) ≤ scale n := by
      by_contra! bad
      have hh := pow_lt_pow_left₀ bad (scale_nonneg _) (by decide : (3:ℕ)≠0)
      rw [scale_cube] at hh
      linarith
    have ha : (a n:ℝ) ≤ (D:ℝ)+((a n-D:ℕ):ℝ) := by exact_mod_cast (show a n ≤ D+(a n-D) by omega)
    dsimp [e] at *
    linarith

  have below_of_down (down : DownJumps) : Below := by
    intro c hc
    let e := (1-c)/2
    have he : 0<e := by dsimp [e]; linarith
    obtain ⟨K,hK,hG⟩ := global_bound (fun t => (a (t-1):ℝ)-a t-e*scale t)
      ((down e he).mono <| fun t h => by linarith)
    filter_upwards [absorb e (K+4) he, eventually_ge_atTop 1] with n hsmall hn
    let D := ⌈e*scale n+K⌉₊
    have hceil : e*scale n+K ≤ (D:ℝ) := Nat.le_ceil _
    have hceil' : (D:ℝ) < e*scale n+K+1 := Nat.ceil_lt_add_one (add_nonneg (mul_nonneg he.le (scale_nonneg _)) hK)
    have hpow := lower_cube n D hn (by
      intro t _ ht
      have hh := hG t
      have hm := mul_le_mul_of_nonneg_left (scale_mono ht) he.le
      exact_mod_cast (show (a (t-1):ℝ) ≤ (a t:ℝ)+D by linarith))
    have hreal : 3*(n:ℝ) ≤ ((a n:ℝ)+D+3)^3 := by exact_mod_cast hpow
    have hu : scale n ≤ (a n:ℝ)+D+3 := by
      by_contra! bad
      have hh := pow_lt_pow_left₀ bad (by positivity) (by decide : (3:ℕ)≠0)
      rw [scale_cube] at hh
      linarith
    dsimp [e] at *
    linarith

  have scale_prev (n : ℕ) : scale n ≤ scale (n-1)+2 := by
    by_contra! h
    have hc := pow_lt_pow_left₀ h (by have := scale_nonneg (n-1); linarith) (by decide : (3:ℕ)≠0)
    have hnat : (n:ℝ) ≤ ((n-1:ℕ):ℝ)+1 := by exact_mod_cast (show n ≤ (n-1)+1 by omega)
    nlinarith [scale_nonneg (n-1), scale_cube n, scale_cube (n-1), sq_nonneg (scale (n-1))]

  have below_of_above (h : Above) : Below := by
    intro c hc
    by_cases hp : 0<c
    · let d := (1+1/c)/2
      have hi : 1 < 1/c := (lt_div_iff₀ hp).mpr (by linarith)
      have hd : 1<d := by dsimp [d]; linarith
      have hd' : d<1/c := by dsimp [d]; linarith
      have hc' : c*d<1 := by linarith [(lt_div_iff₀ hp).mp hd']
      let b := (1+Real.sqrt d)/2
      have hs : 1 < Real.sqrt d := (Real.lt_sqrt (by norm_num)).mpr (by nlinarith)
      have hb : 1<b := by dsimp [b]; linarith
      have hb' : b<Real.sqrt d := by dsimp [b]; linarith
      have hsq : b^2<d := by
        have x := pow_lt_pow_left₀ hb' (by linarith : 0≤b) (by decide : (2:ℕ)≠0)
        rwa [Real.sq_sqrt (by linarith)] at x
      have hh := (tendsto_sub_atTop_nat 1).eventually (h b hb)
      obtain ⟨K,hK⟩ := lower_from_neighbors (b:=b) (d:=d) (by linarith) hsq (by
        filter_upwards [hh] with t ht
        exact ht.trans (mul_le_mul_of_nonneg_left (scale_mono (Nat.sub_le t 1)) (by linarith)))
      filter_upwards [absorb (1-c*d) K (by linarith)] with n hn
      have hx := hK n
      nlinarith only [hx,hn,show 0<d by linarith]
    · filter_upwards [] with n
      exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hp) (scale_nonneg _)).trans (Nat.cast_nonneg _)

  have above_of_below (h : Below) : Above := by
    intro b hb
    have hp : 0<b := by linarith
    have hinv : 1/b<1 := (div_lt_iff₀ hp).mpr (by linarith)
    let c := (1+Real.sqrt (1/b))/2
    have hs : Real.sqrt (1/b)<1 := (Real.sqrt_lt' (by norm_num)).mpr (by nlinarith)
    have hc : c<1 := by dsimp [c]; linarith
    have hc0 : 0<c := by dsimp [c]; positivity
    have hcs : Real.sqrt (1/b)<c := by dsimp [c]; linarith
    have hbc : 1<b*c^2 := by
      have x := pow_lt_pow_left₀ hcs (Real.sqrt_nonneg _) (by decide : (2:ℕ)≠0)
      rw [Real.sq_sqrt (by positivity)] at x
      linarith [(div_lt_iff₀ hp).mp x]
    let d := (c+1)/2
    have hd : d<1 := by dsimp [d]; linarith
    have hdc : c<d := by dsimp [d]; linarith
    have hprev := (tendsto_sub_atTop_nat 1).eventually (h d hd)
    have hgt : ∀ᶠ t : ℕ in atTop, 1<a t := by
      filter_upwards [h c hc,absorb c 2 hc0] with t h1 h2
      exact_mod_cast (show (1:ℝ)<a t by linarith)
    obtain ⟨K,hK⟩ := upper_from_neighbors (c:=c) hc0.le (by
      filter_upwards [hprev,absorb (d-c) (2*d) (by linarith)] with t h1 h2
      have hx := mul_le_mul_of_nonneg_left (scale_prev t) (by linarith : 0≤d)
      linarith) hgt
    filter_upwards [absorb (b*c^2-1) K (by linarith)] with t ht
    have hx := hK t
    have hh : c^2*(a t:ℝ) ≤ c^2*(b*scale t) := by linarith
    exact le_of_mul_le_mul_left hh (sq_pos_of_pos hc0)

  have equiv_of_bounds (hu : Above) (hl : Below) :
      IsEquivalent atTop (fun n : ℕ => (a n:ℝ)) scale := by
    apply (isEquivalent_iff_tendsto_one ?_).mpr
    · apply tendsto_order.mpr
      constructor
      · intro b hb
        have hd : (b+1)/2<1 := by linarith
        filter_upwards [hl _ hd,eventually_ge_atTop 1] with n h hn
        change b < (a n:ℝ)/scale n
        apply (lt_div_iff₀ (scale_pos hn)).mpr
        nlinarith [mul_pos (show 0<(1-b)/2 by linarith) (scale_pos hn)]
      · intro b hb
        have hd : 1<(b+1)/2 := by linarith
        filter_upwards [hu _ hd,eventually_ge_atTop 1] with n h hn
        change (a n:ℝ)/scale n < b
        apply (div_lt_iff₀ (scale_pos hn)).mpr
        nlinarith [mul_pos (show 0<(b-1)/2 by linarith) (scale_pos hn)]
    · filter_upwards [eventually_ge_atTop 1] with n hn
      exact (scale_pos hn).ne'

  have equivalent_of_one_sided (h : UpJumps ∨ DownJumps) :
      IsEquivalent atTop (fun n : ℕ => (a n:ℝ)) scale := by
    rcases h with up|down
    · have hu := above_of_up up
      exact equiv_of_bounds hu (below_of_above hu)
    · have hl := below_of_down down
      exact equiv_of_bounds (above_of_below hl) hl

  have bounds_of_equiv (h : IsEquivalent atTop (fun n : ℕ => (a n:ℝ)) scale) : Above ∧ Below := by
    have hnz : ∀ᶠ n : ℕ in atTop, scale n ≠ 0 :=
      (eventually_ge_atTop 1).mono (fun n hn => (scale_pos hn).ne')
    have hh := (isEquivalent_iff_tendsto_one hnz).mp h
    constructor
    · intro b hb
      filter_upwards [hh.eventually_le_const hb, eventually_ge_atTop 1] with n h' hn
      exact (div_le_iff₀ (scale_pos hn)).mp h'
    · intro c hc
      filter_upwards [hh.eventually_const_le hc, eventually_ge_atTop 1] with n h' hn
      exact (le_div_iff₀ (scale_pos hn)).mp h'

  have jumps_of_equivalent (h : IsEquivalent atTop (fun n : ℕ => (a n:ℝ)) scale) : UpJumps ∧ DownJumps := by
    obtain ⟨hu,hl⟩ := bounds_of_equiv h
    constructor
    · intro ε hε
      let e := min (ε/4) (1/4)
      have he : 0<e := lt_min (by positivity) (by norm_num)
      have he1 : e ≤ 1/4 := min_le_right .. 
      have heε : e ≤ ε/4 := min_le_left ..
      have hdelay := (tendsto_sub_atTop_nat 1).eventually (hl (1-e) (by linarith))
      filter_upwards [hu (1+e) (by linarith),hdelay,absorb (ε-2*e) 2 (by linarith)] with n hu' hl' hs
      have hx := mul_le_mul_of_nonneg_left (scale_prev n) (by linarith : 0≤1-e)
      linarith
    · intro ε hε
      let e := ε/2
      have he : 0<e := by dsimp [e]; positivity
      have hdelay := (tendsto_sub_atTop_nat 1).eventually (hu (1+e) (by linarith))
      filter_upwards [hl (1-e) (by linarith),hdelay] with n hl' hu'
      have hx := mul_le_mul_of_nonneg_left (scale_mono (Nat.sub_le n 1)) (by linarith : 0≤1+e)
      dsimp [e] at *
      linarith

  have upward_iff : IsEquivalent atTop (fun n : ℕ => (a n:ℝ)) scale ↔ UpJumps :=
    ⟨fun h => (jumps_of_equivalent h).1, fun h => equivalent_of_one_sided (.inl h)⟩

  have downward_iff : IsEquivalent atTop (fun n : ℕ => (a n:ℝ)) scale ↔ DownJumps :=
    ⟨fun h => (jumps_of_equivalent h).2, fun h => equivalent_of_one_sided (.inr h)⟩




  let jump (t : ℕ) := a t - a (t-1)

  let JumpRecord (t : ℕ) : Prop :=
    2 ≤ t ∧ ∀ s, 2 ≤ s → s < t → jump s < jump t

  have record_lookup {t : ℕ} (ht : 7 ≤ t) (hr : JumpRecord t) :
      parent t < parent (t-1) ∨ parent (t-1)+1 < parent t := by
    have he := recurrence (t:=t) (by omega)
    have he' := recurrence (t:=t-1) (by omega)
    have hj : jump t = a (parent t) - a (parent (t-1)) := by
      unfold jump
      omega
    by_contra! hn
    by_cases hass : parent t = parent (t-1)
    · rw [hass, Nat.sub_self] at hj
      have hx := hr.2 2 (by omega) (by omega)
      omega
    · have hstep : parent t = parent (t-1)+1 := by omega
      have hp := parent_pos (t-1)
      have hpr : 2 ≤ parent t := by omega
      have hdec := hr.2 (parent t) hpr (parent_lt (by omega))
      have hsame : jump (parent t) = jump t := by
        rw [hj]
        unfold jump
        rw [show parent t - 1 = parent (t-1) by omega]
      omega

  have jump_real_bound {t : ℕ} {z : ℝ} (hz : 0≤z)
      (h : (a t:ℝ) ≤ (a (t-1):ℝ)+z) : (jump t:ℝ) ≤ z := by
    unfold jump
    by_cases hc : a (t-1) ≤ a t
    · rw [Nat.cast_sub hc]; linarith
    · simpa [Nat.sub_eq_zero_of_le (by omega : a t ≤ a (t-1))]

  have up_of_records (h : ∀ ε : ℝ, 0<ε → ∀ᶠ t : ℕ in atTop,
      JumpRecord t → (jump t:ℝ) ≤ ε*scale t) : UpJumps := by
    intro ε hε
    have he : 0<ε/2 := by positivity
    classical
    let err (t : ℕ) : ℝ := if JumpRecord t then (jump t:ℝ)-(ε/2)*scale t else 0
    obtain ⟨K,hK,hglobal⟩ := global_bound err <| (h _ he).mono (by
      intro t ht
      by_cases h' : JumpRecord t
      · simpa [err,h',sub_nonpos] using ht h'
      · simp [err,h'])
    have hb (t : ℕ) (ht : 2 ≤ t) : (jump t:ℝ) ≤ (ε/2)*scale t+K := by
      induction t using Nat.strong_induction_on with
      | h t ih =>
        by_cases hrec : JumpRecord t
        · have hi := hglobal t
          simp only [err,if_pos hrec] at hi
          linarith
        · simp only [JumpRecord, ht, true_and, not_forall, not_lt] at hrec
          obtain ⟨s,hs,hs',hle⟩ := hrec
          have hh := ih s hs' hs
          have hle' : (jump t:ℝ) ≤ jump s := by exact_mod_cast hle
          have hm := mul_le_mul_of_nonneg_left (scale_mono hs'.le) he.le
          linarith
    filter_upwards [absorb (ε/2) K he,eventually_ge_atTop 2] with t h1 h2
    have hh := hb t h2
    have hd : (a t:ℝ) ≤ (a (t-1):ℝ)+(jump t:ℝ) := by
      exact_mod_cast (show a t ≤ a (t-1)+jump t by unfold jump; omega)
    linarith



  have parents_bound {t : ℕ} (ht : 7 ≤ t) (z : ℝ) :
      ((a (parent t):ℝ) ≤ (a (parent (t-1)):ℝ)+z) ↔
      ((a t:ℝ) ≤ (a (t-1):ℝ)+z) := by
    have h1 : (a t:ℝ) = (a (parent t):ℝ)+1 := by exact_mod_cast recurrence (t:=t) (by omega)
    have h2 : (a (t-1):ℝ) = (a (parent (t-1)):ℝ)+1 := by exact_mod_cast recurrence (t:=t-1) (by omega)
    constructor <;> intro hh <;> linarith
  have combine : H1 → H2 → type_of% @OMA.S_oeis_a339932.main := by
    intro h1 h2
    apply upward_iff.mpr
    apply up_of_records
    intro ε he
    filter_upwards [h1 ε he,h2 ε he,eventually_ge_atTop 7] with t hb hf ht
    intro hr
    have he' := (record_lookup ht hr).elim (hb hr) (hf hr)
    exact jump_real_bound (mul_nonneg he.le (scale_nonneg t)) ((parents_bound ht _).mp he')

  have iff_steps : (type_of% @OMA.S_oeis_a339932.main) ↔ H1 ∧ H2 := by
    refine ⟨?_,fun h => combine h.1 h.2⟩
    intro h
    have hu := upward_iff.mp h
    constructor <;> intro ε he <;>
      filter_upwards [hu ε he,eventually_ge_atTop 7] with t ht hn <;>
      exact fun _ _ => (parents_bound hn _).mpr ht
  exact ⟨upward_iff,downward_iff,iff_steps⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a339932.main :=
  fun h1 h2 => jump_criteria.2.2.mpr ⟨h1,h2⟩

end OMA.R_oeis_a339932_R1
