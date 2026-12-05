import OMAStatements.S_oeis_a125731

/-!
For a prospective target n, run the allowed moves backwards by replacing it
with (w*n-1)/3, where w is the least of 1,2,4,8 that keeps the predecessor
integral and prime to 3. Starting on a residue class modulo 243, the first
four replacements act on the whole arithmetic progression by affine maps.
In 156 of the 162 admissible classes one of those maps gives strict descent.
For the other six classes we verify descent up to one million. At arbitrary
scales a ternary sum bounds the proportion without descent. A separate
construction gives unbounded reachable integers in every admissible class.
A sparse word certificate leaves 81 candidate classes modulo 3^22. In every
ternary subprogression with unit constant term there is a further progression
with arbitrarily strong prescribed contraction. Descent witnesses nevertheless
need unbounded depth in every neighborhood of the class of 1.
-/
namespace OMA.R_oeis_a125731_R1

open OMA.S_oeis_a125731 Relation

private theorem halve_pow (e n : ℕ) : ReflTransGen Step (2 ^ e * n) n := by
  induction e with
  | zero => simpa only [pow_zero, one_mul] using (ReflTransGen.refl : ReflTransGen Step n n)
  | succ e ih =>
    rw [pow_succ', mul_assoc]
    exact ih.head (Or.inr ⟨even_two_mul _, by omega⟩)

private theorem affine_step (s b u v e t : ℕ)
    (hs : 3 * u = 2 ^ e * s) (hb : 3 * v + 1 = 2 ^ e * b) :
    ReflTransGen Step (u*t+v) (s*t+b) := by
  have he : 3 * (u*t+v) + 1 = 2 ^ e * (s*t+b) := by
    linear_combination t * hs + hb
  exact (halve_pow e _).head (Or.inl he.symm)

/-- Every member of a certified progression has a positive smaller
predecessor not divisible by 3. No reachability conjecture is assumed. -/
theorem descent (n : ℕ) (hn : ¬ 3 ∣ n)
    (hex : n % 243 ∉ [1, 41, 122, 149, 176, 203]) :
    ∃ m : ℕ, 0 < m ∧ m < n ∧ ¬ 3 ∣ m ∧ ReflTransGen Step m n := by
  let scale (b : ℕ) := if b % 9 ∈ [4,7] then 1 else if b % 9 ∈ [2,8] then 2
    else if b % 9 = 1 then 4 else 8
  let advance (p : ℕ × ℕ) := (scale p.2 * p.1 / 3, (scale p.2 * p.2 - 1) / 3)
  let state (r j : ℕ) := advance^[j] (243, r)
  have table : ∀ r : Fin 243, ¬ 3 ∣ r.val → r.val ∉ [1,41,122,149,176,203] →
      (∀ j : Fin 4, ∃ e : Fin 4,
        3 * (state r (j.val+1)).1 = 2 ^ e.val * (state r j).1 ∧
        3 * (state r (j.val+1)).2 + 1 = 2 ^ e.val * (state r j).2) ∧
      ∃ j : Fin 5, (state r j).1 ≤ 243 ∧ 0 < (state r j).2 ∧
        (state r j).2 < r ∧ 3 ∣ (state r j).1 ∧ ¬ 3 ∣ (state r j).2 := by
    decide +kernel
  let r : Fin 243 := ⟨n % 243, Nat.mod_lt _ (by decide)⟩
  let t := n / 243
  have hn' : n = 243*t+r.val := by dsimp [t,r]; omega
  obtain ⟨steps, j, hs, hb, hlt, hdiv, hunit⟩ := table r (by omega) hex
  let val (k : ℕ) := (state r k).1 * t + (state r k).2
  have path (k : ℕ) (hk : k ≤ 4) : ReflTransGen Step (val k) n := by
    induction k with
    | zero => change ReflTransGen Step (243*t+r.val) n; rw [← hn']
    | succ k ih =>
      obtain ⟨e, he, he'⟩ := steps ⟨k, by omega⟩
      exact (affine_step _ _ _ _ e t he he').trans (ih (by omega))
  refine ⟨val j, ?_, ?_, ?_, path j (by omega)⟩
  · dsimp [val]; omega
  · unfold val
    have := Nat.mul_le_mul_right t hs
    omega
  · exact fun h => hunit ((Nat.dvd_add_iff_right (dvd_mul_of_dvd_left hdiv t)).mpr h)

/-- Split a sum into the three residue classes of its index. -/
private theorem sum_triples (f : ℕ → ℕ) (l : ℕ) :
    ∑ t ∈ Finset.range (3*l), f t =
      ∑ j ∈ Finset.range 3, ∑ t ∈ Finset.range l, f (3*t+j) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    simp only [Finset.sum_range_succ (n := l), Finset.sum_add_distrib]
    simp [Finset.sum_range_succ, Nat.add_assoc]

/-- A uniform upper bound on the number of targets with no descent in a block.
The targets are b, b+3, ..., b+3*(3^k-1), where b can be any positive
integer prime to 3. The relative upper bound is 2*(7/9)^k. -/
theorem count_without_descent (k b : ℕ) (hb : ¬ 3 ∣ b) :
    let bad (n : ℕ) := ¬ ∃ m : ℕ, 0 < m ∧ m < n ∧ ¬ 3 ∣ m ∧ ReflTransGen Step m n
    open Classical in
    3^k * ((Finset.range (3^k)).filter (fun t => bad (3*t+b))).card ≤
      (if b % 3 = 1 then 1 else 2) * 7^k := by
  let w (n : ℕ) : ℕ := if n % 9 ∈ [4,7] then 1 else if n % 9 ∈ [2,8] then 2
    else if n % 9 = 1 then 4 else 8
  let p (n : ℕ) := (w n * n - 1) / 3
  let v (n : ℕ) : ℕ := if n % 3 = 1 then 1 else 2
  have wperiod (n : ℕ) : w n = w (n%9) := by simp [w]
  have wpos (n : ℕ) : 0 < w n := by dsimp [w]; split_ifs <;> decide
  have localdata : ∀ r : Fin 9, ¬ 3 ∣ r.val →
      0 < p r ∧ ¬ 3 ∣ p r ∧ ¬ 3 ∣ w r ∧
      ∃ e : Fin 4, w r = 2^e.val ∧ 3*p r + 1 = w r * r := by decide +kernel
  have shift (s x t : ℕ) (hx : ¬ 3 ∣ x) :
      w (9*s*t+x) = w x ∧ p (9*s*t+x) = 3*(w x*s)*t + p x := by
    have hw : w (9*s*t+x) = w x := by simp [w, Nat.add_mod, Nat.mul_mod]
    refine ⟨hw, ?_⟩
    have hx' : 0 < w x * x := Nat.mul_pos (wpos x) (by omega)
    have he : w x * (9*s*t+x) = 9*(w x*s)*t + w x*x := by ring
    dsimp only [p]
    rw [hw, he]
    have hh : 9*(w x*s)*t = 3*(3*(w x*s)*t) := by ring
    rw [hh]; omega
  have data (n : ℕ) (hn : ¬ 3 ∣ n) :
      0 < p n ∧ ¬ 3 ∣ p n ∧ ¬ 3 ∣ w n ∧ ∃ e : Fin 4,
        w n = 2^e.val ∧ 3*p n + 1 = w n * n := by
    let r : Fin 9 := ⟨n%9, Nat.mod_lt _ (by decide)⟩
    obtain ⟨hp, hu, hw, e, he, hstep⟩ := localdata r (by dsimp [r]; omega)
    have hn' : n = 9*1*(n/9)+r.val := by dsimp [r]; omega
    obtain ⟨h₁,h₂⟩ := shift 1 r (n/9) (by dsimp [r]; omega)
    rw [← hn'] at h₁ h₂
    rw [mul_assoc 3] at h₂
    refine ⟨by omega, by omega, h₁ ▸ hw, e, h₁.trans he, ?_⟩
    calc
      3*p n + 1 = 9*(n/9)*w r + (3*p r+1) := by rw [h₂]; ring
      _ = w n*n := by rw [hstep,h₁]; nth_rw 2 [hn']; ring
  have localmass : ∀ s : Fin 3, ∀ r : Fin 9, ¬ 3 ∣ s.val → ¬ 3 ∣ r.val →
      (∑ j ∈ Finset.range 3, w (3*s*j+r) * v (p (3*s*j+r))) = 7*v r := by
    decide +kernel
  have mass (s b : ℕ) (hs : ¬ 3 ∣ s) (hb : ¬ 3 ∣ b) :
      (∑ j ∈ Finset.range 3, w (3*s*j+b) * v (p (3*s*j+b))) = 7*v b := by
    have periodic (x : ℕ) (h : ¬ 3 ∣ x) :
        w x * v (p x) = w (x%9) * v (p (x%9)) := by
      have := (shift 1 (x%9) (x/9) (by omega)).2
      rw [show 9*1*(x/9)+x%9=x by omega] at this
      simp [this, v, wperiod x, Nat.add_mod, Nat.mul_mod]
    have term (j : ℕ) :
        w (3*s*j+b) * v (p (3*s*j+b)) =
          w (3*(s%3)*j+b%9) * v (p (3*(s%3)*j+b%9)) := by
      have h₁ : 3*s*j = 3*(s*j) := by ring
      have h₂ : 3*(s%3)*j = 3*((s%3)*j) := by ring
      rw [periodic _ (by rw [h₁]; omega), periodic (3*(s%3)*j+b%9) (by rw [h₂]; omega)]
      have he : (3*s*j+b)%9 = (3*(s%3)*j+b%9)%9 := by
        have h : 3*s*j+b = 9*((s/3)*j+b/9) + (3*(s%3)*j+b%9) := by
          have hs' := Nat.mod_add_div s 3
          have hb' := Nat.mod_add_div b 9
          linear_combination 3*j*(-hs') - hb'
        rw [h]; simp [Nat.add_mod, Nat.mul_mod]
      rw [he]
    rw [Finset.sum_congr rfl (fun j _ => term j)]
    have h := localmass ⟨s%3,by omega⟩ ⟨b%9,by omega⟩ (by dsimp; omega) (by dsimp; omega)
    simpa [v, Nat.mod_mod_of_dvd b (by decide : 3 ∣ 9)] using h
  let cost : ℕ → ℕ → ℕ := Nat.rec v (fun _ prev n => w n * prev (p n))
  have moment (i s b : ℕ) (hs : ¬ 3 ∣ s) (hb : ¬ 3 ∣ b) :
      (∑ t ∈ Finset.range (3^i), cost i (3*s*t+b)) = 7^i * v b := by
    induction i generalizing s b with
    | zero => simp [cost]
    | succ i ih =>
      rw [pow_succ', sum_triples]
      have block (j : ℕ) :
          (∑ t ∈ Finset.range (3^i), cost (i+1) (3*s*(3*t+j)+b)) =
            7^i * (w (3*s*j+b) * v (p (3*s*j+b))) := by
        let x := 3*s*j+b
        have hx : ¬ 3 ∣ x := by dsimp [x]; rw [mul_assoc]; omega
        obtain ⟨_, hpu, hwu, _⟩ := data x hx
        have eqterm (t : ℕ) : cost (i+1) (3*s*(3*t+j)+b) =
            w x * cost i (3*(w x*s)*t+p x) := by
          have he : 3*s*(3*t+j)+b = 9*s*t+x := by dsimp [x]; ring
          change w _ * cost i (p _) = _
          rw [he,(shift s x t hx).1,(shift s x t hx).2]
        rw [Finset.sum_congr rfl (fun t _ => eqterm t), ← Finset.mul_sum,
          ih _ _ (fun h => (Nat.prime_three.dvd_mul.mp h).elim hwu hs) hpu]
        ring
      rw [Finset.sum_congr rfl (fun j _ => block j), ← Finset.mul_sum, mass s b hs hb,
        pow_succ]
      ring
  have trajectory (i n : ℕ) (hn : ¬ 3 ∣ n) :
      ∃ u, 0 < u ∧ ¬ 3 ∣ u ∧ ReflTransGen Step u n ∧ 3^i*u ≤ cost i n * n := by
    induction i generalizing n with
    | zero => refine ⟨n, by omega, hn, .refl, ?_⟩; simp [cost, v]; split_ifs <;> omega
    | succ i ih =>
      obtain ⟨_,hu,_,e,hw,he⟩ := data n hn
      obtain ⟨u,hpos,h3,path,hbound⟩ := ih (p n) hu
      refine ⟨u,hpos,h3,path.trans ((halve_pow e n).head (Or.inl (hw ▸ he).symm)), ?_⟩
      change 3^(i+1)*u ≤ (w n * cost i (p n))*n
      calc
        _ = 3*(3^i*u) := by ring
        _ ≤ 3*(cost i (p n)*p n) := by gcongr
        _ = cost i (p n)*(3*p n) := by ring
        _ ≤ cost i (p n)*(w n*n) := Nat.mul_le_mul_left _ (he ▸ Nat.le_succ _)
        _ = _ := by ring
  classical
  let bad (n : ℕ) := ¬ ∃ m : ℕ, 0 < m ∧ m < n ∧ ¬ 3 ∣ m ∧ ReflTransGen Step m n
  let S := (Finset.range (3^k)).filter (fun t => bad (3*t+b))
  change 3^k*S.card ≤ v b * 7^k
  calc
    _ = ∑ _t ∈ S, 3^k := by simp [mul_comm]
    _ ≤ ∑ t ∈ S, cost k (3*t+b) := by
      apply Finset.sum_le_sum
      intro t ht
      have hbad := (Finset.mem_filter.mp (show t ∈ S from ht)).2
      obtain ⟨u, hpos, hunit, path, bound⟩ := trajectory k (3*t+b) (by omega)
      have hle : 3*t+b ≤ u := by
        by_contra! hlt
        exact hbad ⟨u, hpos, hlt, hunit, path⟩
      exact Nat.le_of_mul_le_mul_right ((Nat.mul_le_mul_left _ hle).trans bound) (by omega)
    _ ≤ ∑ t ∈ Finset.range (3^k), cost k (3*t+b) :=
      Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ = _ := by simpa [mul_comm] using moment k 1 b (by decide) hb

/-- The block estimate on each progression modulo 243, uniformly in its
starting point.  The six exceptional classes are included. -/
theorem count_without_descent_mod243 (k b : ℕ) (hb : ¬ 3 ∣ b) :
    let bad (n : ℕ) := ¬ ∃ m : ℕ, 0 < m ∧ m < n ∧ ¬ 3 ∣ m ∧ ReflTransGen Step m n
    open Classical in
    3^(k+4) * ((Finset.range (3^k)).filter (fun t => bad (243*t+b))).card ≤
      (if b % 3 = 1 then 1 else 2) * 7^(k+4) := by
  classical
  let bad (n : ℕ) := ¬ ∃ m : ℕ, 0 < m ∧ m < n ∧ ¬ 3 ∣ m ∧ ReflTransGen Step m n
  let S := (Finset.range (3^k)).filter (fun t => bad (243*t+b))
  let T := (Finset.range (3^(k+4))).filter (fun t => bad (3*t+b))
  have card : S.card ≤ T.card := by
    apply Finset.card_le_card_of_injOn (fun t => 81*t)
    · intro t ht
      obtain ⟨ht,hb'⟩ := Finset.mem_filter.mp (show t ∈ S from ht)
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_range.mpr ?_, ?_⟩
      · have := Finset.mem_range.mp ht
        rw [pow_add]; norm_num; omega
      · change bad (3*(81*t)+b)
        rwa [← mul_assoc]
    · intro x hx y hy h
      change 81*x=81*y at h
      omega
  exact (Nat.mul_le_mul_left _ card).trans (count_without_descent (k+4) b hb)

private theorem reachable_along {m n : ℕ} (p : ReflTransGen Step m n)
    (h : ∃ k, m ∈ reach k) : ∃ k, n ∈ reach k := by
  induction p with
  | refl => exact h
  | tail _ step ih =>
    obtain ⟨k,hk⟩ := ih
    exact ⟨k+1,_,hk,step⟩

/-- Each admissible class modulo 243 contains arbitrarily large targets
reachable from 1. The paths first repeat x ↦ 3*x+1 and then halve. -/
theorem unbounded_reachable_in_class (r : Fin 243) (hr : ¬ 3 ∣ r.val) (L : ℕ) :
    ∃ n : ℕ, L ≤ n ∧ n%243 = r.val ∧ ∃ k, n ∈ reach k := by
  have powers : ∀ a : Fin 243, ¬ 3 ∣ a.val → ∃ e : Fin 162,
      (2^(e.val+1)*a.val+1)%243=0 := by decide +kernel
  obtain ⟨e,he⟩ := powers r hr
  have seed (j : ℕ) : ∃ x : ℕ, j ≤ x ∧ 2*x+1=3^(j+1) ∧ ∃ k, x ∈ reach k := by
    induction j with
    | zero => exact ⟨1, by decide, by decide, 0, rfl⟩
    | succ j ih =>
      obtain ⟨x,hx,ha,k,hk⟩ := ih
      refine ⟨3*x+1,by omega,?_,k+1,x,hk,Or.inl rfl⟩
      rw [pow_succ (n := j+1), ← ha]; ring
  have lift (d : ℕ) : ∃ N u : ℕ, 5 ≤ N ∧ L ≤ u ∧ 2^(d+1)*u+1=3^N := by
    induction d with
    | zero =>
      obtain ⟨x,hx,he,_⟩ := seed (L+4)
      exact ⟨L+4+1,x,by omega,by omega,he⟩
    | succ d ih =>
      obtain ⟨N,u,hN,hu,h⟩ := ih
      refine ⟨N+N,2^d*u^2+u,by omega,by omega,?_⟩
      rw [pow_add 3 N N,← h]
      ring
  obtain ⟨N,u,hN,hu,h⟩ := lift e.val
  refine ⟨u,hu,?_,?_⟩
  · have hd : 243 ∣ 3^N := by
      change 3^5 ∣ 3^N
      exact pow_dvd_pow 3 hN
    have hm : 2^(e.val+1)*u+1 ≡ 2^(e.val+1)*r.val+1 [MOD 243] := by
      change _ % 243 = _ % 243
      rw [h, Nat.mod_eq_zero_of_dvd hd, he]
    have hc : Nat.Coprime 243 (2^(e.val+1)) :=
      (by decide : Nat.Coprime 243 2).pow_right _
    have hc' := Nat.ModEq.cancel_left_of_coprime hc (hm.add_right_cancel' 1)
    simpa [Nat.ModEq, Nat.mod_eq_of_lt r.isLt] using hc'
  · obtain ⟨x,_,hx,hreach⟩ := seed (N-1)
    rw [show N-1+1=N by omega, ← h, pow_succ'] at hx
    have hx' : x=2^e.val*u := by rw [mul_assoc] at hx; omega
    exact reachable_along (halve_pow e u) (hx' ▸ hreach)

/-- A ternary sieve certifies descent for all exceptional targets up to a million. -/
private theorem exceptional_below (n : ℕ) (hn : 1 < n) (hbound : n ≤ 1000000)
    (hr : n % 243 ∈ [1,41,122,149,176,203]) :
    ∃ m : ℕ, 0 < m ∧ m < n ∧ ¬ 3 ∣ m ∧ ReflTransGen Step m n := by
  let exponent (x : ℕ) : ℕ := if x%9 ∈ [4,7] then 0 else if x%9 ∈ [2,8] then 1
    else if x%9 = 1 then 2 else 3
  let check (b : ℕ) : ℕ → ℕ → Bool := Nat.rec (fun _ => false) (fun _ prev x =>
    let z := 2^(exponent x)*x
    let y := (z-1)/3
    decide (3*y+1 = z) && (decide (0 < y ∧ y < b ∧ ¬ 3 ∣ y) || prev y))
  have sound (b i x : ℕ) (h : check b i x = true) :
      ∃ m : ℕ, 0 < m ∧ m < b ∧ ¬ 3 ∣ m ∧ ReflTransGen Step m x := by
    induction i generalizing x with
    | zero => contradiction
    | succ i ih =>
      let y := (2^(exponent x)*x-1)/3
      change (decide (3*y+1 = 2^(exponent x)*x) &&
        (decide (0 < y ∧ y < b ∧ ¬ 3 ∣ y) || check b i y)) = true at h
      obtain ⟨he,h'⟩ := Bool.and_eq_true_iff.mp h
      have path : ReflTransGen Step y x :=
        (halve_pow (exponent x) x).head (Or.inl (of_decide_eq_true he).symm)
      rcases Bool.or_eq_true_iff.mp h' with h₁ | h₂
      · obtain ⟨hp,hl,hu⟩ := of_decide_eq_true h₁
        exact ⟨y,hp,hl,hu,path⟩
      · obtain ⟨m,hp,hl,hu,hm⟩ := ih y h₂
        exact ⟨m,hp,hl,hu,hm.trans path⟩
  -- Try the same inverse moves simultaneously on an entire progression.
  let probe (S B : ℕ) : ℕ → ℕ → ℕ → Bool := Nat.rec (fun _ _ => false)
    (fun _ prev s b => decide (s ≤ S ∧ 0 < b ∧ b < B ∧ 3 ∣ s ∧ ¬ 3 ∣ b) ||
      (let w := 2^exponent b
       let u := w*s/3
       let v := (w*b-1)/3
       decide (3*u=w*s ∧ 3*v+1=w*b) && prev u v))
  let smaller (n : ℕ) := ∃ m : ℕ, 0 < m ∧ m < n ∧ ¬ 3 ∣ m ∧ ReflTransGen Step m n
  have probe_sound (S B i s b t : ℕ) (h : probe S B i s b = true) :
      ∃ m : ℕ, 0 < m ∧ m < S*t+B ∧ ¬ 3 ∣ m ∧ ReflTransGen Step m (s*t+b) := by
    induction i generalizing s b with
    | zero => contradiction
    | succ i ih =>
      let w := 2^exponent b
      let u := w*s/3
      let v := (w*b-1)/3
      change (decide (s ≤ S ∧ 0 < b ∧ b < B ∧ 3 ∣ s ∧ ¬ 3 ∣ b) ||
        (decide (3*u=w*s ∧ 3*v+1=w*b) && probe S B i u v)) = true at h
      rcases Bool.or_eq_true_iff.mp h with h | h
      · obtain ⟨hs,hp,hl,hd,hu⟩ := of_decide_eq_true h
        exact ⟨s*t+b,by omega,Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right t hs) hl,
          fun d => hu ((Nat.dvd_add_iff_right (dvd_mul_of_dvd_left hd t)).mpr d),.refl⟩
      · obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp h
        obtain ⟨hs,hb⟩ := of_decide_eq_true h₁
        obtain ⟨m,hp,hl,hu,path⟩ := ih u v h₂
        exact ⟨m,hp,hl,hu,path.trans (affine_step s b u v (exponent b) t hs hb)⟩
  -- Split an undecided progression into its three ternary lifts. After eight
  -- splits its spacing exceeds one million, so at most its first term matters.
  let cover : ℕ → ℕ → ℕ → Bool := Nat.rec
    (fun s b => decide (1000000 < s) &&
      (decide (b ≤ 1 ∨ 1000000 < b) || check b 32 b))
    (fun _ prev s b => probe s b 14 s b ||
      (prev (3*s) b && prev (3*s) (s+b) && prev (3*s) (2*s+b)))
  have cover_sound (i s b t : ℕ) (hp : 1 < s*t+b) (hl : s*t+b ≤ 1000000)
      (h : cover i s b = true) : smaller (s*t+b) := by
    induction i generalizing s b t with
    | zero =>
      obtain ⟨hs,hb⟩ := Bool.and_eq_true_iff.mp h
      have hS : 1000000 < s := of_decide_eq_true hs
      have ht : t=0 := by
        by_contra! ht
        have := Nat.mul_le_mul_left s (show 1 ≤ t by omega)
        simp only [mul_one] at this
        omega
      subst t
      simp only [mul_zero,zero_add] at hp hl ⊢
      exact sound b 32 b ((Bool.or_eq_true_iff.mp hb).resolve_left
        (by simp [hp.not_ge,not_lt_of_ge hl]))
    | succ i ih =>
      rcases Bool.or_eq_true_iff.mp h with ha | hd
      · exact probe_sound s b 14 s b t ha
      · obtain ⟨hab,hc⟩ := Bool.and_eq_true_iff.mp hd
        obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp hab
        have ht := Nat.mod_add_div t 3
        rcases (show t%3=0 ∨ t%3=1 ∨ t%3=2 by omega) with h | h | h
        · have he : s*t+b = (3*s)*(t/3)+b := by
            rw [h] at ht; linear_combination s*(-ht)
          rw [he] at hp hl ⊢
          exact ih _ _ _ hp hl ha
        · have he : s*t+b = (3*s)*(t/3)+(s+b) := by
            rw [h] at ht; linear_combination s*(-ht)
          rw [he] at hp hl ⊢
          exact ih _ _ _ hp hl hb
        · have he : s*t+b = (3*s)*(t/3)+(2*s+b) := by
            rw [h] at ht; linear_combination s*(-ht)
          rw [he] at hp hl ⊢
          exact ih _ _ _ hp hl hc
  have table : ∀ r ∈ [1,41,122,149,176,203], cover 8 243 r = true := by decide +kernel
  have hrep : 243*(n/243)+n%243=n := by omega
  have result := cover_sound 8 243 (n%243) (n/243) (by rwa [hrep]) (by rwa [hrep]) (table _ hr)
  rwa [hrep] at result

private theorem reach_of_descent (N : ℕ) (D : ∀ n, 1 < n → n ≤ N → ¬ 3 ∣ n →
    ∃ m : ℕ, 0 < m ∧ m < n ∧ ¬ 3 ∣ m ∧ ReflTransGen Step m n)
    (n : ℕ) (hn : 0 < n) (hN : n ≤ N) (hu : ¬ 3 ∣ n) : ∃ k, n ∈ reach k := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases base : n = 1
    · exact ⟨0,base⟩
    obtain ⟨m,hp,hl,hu',path⟩ := D n (by omega) hN hu
    have h := ih m hl hp (by omega) hu'
    exact reachable_along path h

/-- Unconditional reachability throughout the first million positive integers
coprime to 3, including all six exceptional residues. -/
theorem reach_below_million (n : ℕ) (hn : 0 < n) (hN : n ≤ 1000000) (hu : ¬ 3 ∣ n) :
    ∃ k, n ∈ reach k := by
  apply reach_of_descent 1000000 _ n hn hN hu
  intro x hp hmax hunit
  by_cases hr : x % 243 ∈ [1,41,122,149,176,203]
  · exact exceptional_below x hp hmax hr
  · exact descent x hunit hr

/-- Inside every admissible ternary progression there is a whole ternary
subprogression admitting any prescribed factor of strict descent. -/
theorem contracting_subprogression (a b C : ℕ) (hb : ¬ 3 ∣ b) :
    ∃ h j : ℕ, ∀ t : ℕ, let n := 3^a*(3^h*t+j)+b
      ∃ m : ℕ, 0 < m ∧ ¬ 3 ∣ m ∧ C*m < n ∧ ReflTransGen Step m n := by
  have single (x : ℕ) (hx : ¬ 3 ∣ x) :
      ∃ e v : ℕ, ¬ 3 ∣ v ∧ 3*v+1=2^e*x := by
    have base : ∀ r : Fin 9, ¬ 3 ∣ r.val → ∃ e : Fin 4,
        let v := (2^e.val*r.val-1)/3
        ¬ 3 ∣ v ∧ 3*v+1=2^e.val*r.val := by decide +kernel
    let r : Fin 9 := ⟨x%9,by omega⟩
    obtain ⟨e,hu,he⟩ := base r (by dsimp [r]; omega)
    let v := (2^e.val*r.val-1)/3
    have hrep : x=9*(x/9)+r.val := by dsimp [r]; omega
    refine ⟨e,3*(2^e.val*(x/9))+v,?_,?_⟩
    · change ¬ 3 ∣ v at hu; omega
    · change 3*v+1=2^e.val*r.val at he
      calc
        _ = 9*(2^e.val*(x/9))+(3*v+1) := by ring
        _ = 2^e.val*x := by rw [he]; nth_rw 2 [hrep]; ring
  have initialPath (p b : ℕ) (hu : ¬ 3 ∣ b) :
      ∃ A B : ℕ, ¬ 3 ∣ A ∧ ∀ t, ReflTransGen Step (A*t+B) (3^p*t+b) := by
    induction p generalizing b with
    | zero => exact ⟨1,b,by decide,fun _ => .refl⟩
    | succ p ih =>
      obtain ⟨e,v,hv,he⟩ := single b hu
      obtain ⟨A,B,hA,path⟩ := ih v hv
      refine ⟨A*2^e,B,fun h => (Nat.prime_three.dvd_mul.mp h).elim hA ?_,?_⟩
      · exact fun h => (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h)
      · intro t
        rw [mul_assoc]
        have step := affine_step (3^(p+1)) b (3^p*2^e) v e t (by ring) he
        rw [mul_assoc] at step
        exact (path _).trans step
  have digit (A v : ℕ) (hA : ¬ 3 ∣ A) : ∃ z : ℕ, (A*z+v)%3=1 := by
    have choices : ∀ u w : Fin 3, u.val ≠ 0 → ∃ z : Fin 3,
        (u.val*z.val+w.val)%3=1 := by decide +kernel
    obtain ⟨z,h⟩ := choices ⟨A%3,by omega⟩ ⟨v%3,by omega⟩ (by dsimp; omega)
    refine ⟨z,?_⟩
    simpa [Nat.add_mod,Nat.mul_mod] using h
  have tailpath (h A B : ℕ) (hA : ¬ 3 ∣ A) :
      ∃ j v : ℕ, ∀ t, ReflTransGen Step (A*t+v) (A*(3^h*t+j)+B) := by
    induction h with
    | zero => exact ⟨0,B,fun _ => by simp only [pow_zero,one_mul,add_zero]; exact .refl⟩
    | succ h ih =>
      obtain ⟨j,v,path⟩ := ih
      obtain ⟨z,hz⟩ := digit A v hA
      let v' := (A*z+v)/3
      have hv : 3*v'+1=A*z+v := by dsimp [v']; omega
      refine ⟨3^h*z+j,v',fun t => ?_⟩
      have one := affine_step (3*A) (A*z+v) A v' 0 t (by ring) (by simpa using hv)
      have he : 3*A*t+(A*z+v)=A*(3*t+z)+v := by ring
      rw [he] at one
      convert one.trans (path (3*t+z)) using 2; ring
  obtain ⟨A,B,hA,path⟩ := initialPath a b hb
  let h := C*A+1
  have hs : C*A < 3^a*3^h := by
    have p : h < 3^h := Nat.lt_pow_self (by decide)
    have pone : 1 ≤ 3^a := (show 0 < 3^a by positivity)
    have p' := Nat.mul_le_mul_right (3^h) pone
    simp only [one_mul] at p'
    exact (show C*A < h from Nat.lt_succ_self _).trans (p.trans_le p')
  obtain ⟨j,v,tail⟩ := tailpath h A B hA
  obtain ⟨z,hz⟩ := digit A v hA
  let d := 3*(C*v+1)+z
  refine ⟨h+1,3^h*d+j,fun t => ?_⟩
  let T := 3*t+d
  let n := 3^a*(3^(h+1)*t+(3^h*d+j))+b
  have hn : n=(3^a*3^h)*T+(3^a*j+b) := by dsimp [n,T]; ring
  have hunit : (A*T+v)%3=1 := by simpa [T,d,Nat.add_mod,Nat.mul_mod] using hz
  refine ⟨A*T+v,by omega,by omega,?_,?_⟩
  · change C*(A*T+v)<n
    have hl := Nat.mul_le_mul_right T (show C*A+1 ≤ 3^a*3^h from hs)
    rw [Nat.add_mul,one_mul] at hl
    rw [hn,Nat.mul_add,← mul_assoc]
    dsimp [T,d] at *
    omega
  · have result := (tail T).trans (path (3^h*T+j))
    convert result using 2; dsimp [T]; ring

/-- If the endpoint is 1 modulo 3^(D+1), every path to it from a smaller
positive unit needs more than D uses of x ↦ 3*x+1, regardless of the number
of halvings. The function d records the cumulative count along the path. -/
theorem depth_obstruction (x d : ℕ → ℕ) (k : ℕ) (hx : ¬ 3 ∣ x 0)
    (walk : ∀ i < k, (x (i+1)=3*x i+1 ∧ d (i+1)=d i+1) ∨
      (x i=2*x (i+1) ∧ d (i+1)=d i))
    (endpoint : x k % 3^(d k+1)=1) : x k ≤ x 0 := by
  have units (i : ℕ) (hi : i ≤ k) : ¬ 3 ∣ x i := by
    induction i with
    | zero => exact hx
    | succ i ih =>
      rcases walk i (by omega) with ⟨h,_⟩ | ⟨h,_⟩
      · omega
      · have := ih (by omega); omega
  have lift (j : ℕ) (hj : j ≤ k) (t u : ℕ) (hu : 0 < u)
      (eqn : x j = 3^(d j+1)*t+u) (bound : u*x k ≤ x j) : x k ≤ x 0 := by
    induction j generalizing t u with
    | zero =>
      have h := Nat.mul_le_mul_right (x k) (show 1 ≤ u by omega)
      simpa only [one_mul] using h.trans bound
    | succ i ih =>
      rcases walk i (by omega) with ⟨hs,hc⟩ | ⟨hs,hc⟩
      · rw [hc,pow_succ' 3 (d i+1),mul_assoc] at eqn
        let v := (u-1)/3
        have hv : 3*v+1=u := by dsimp [v]; omega
        have old : x i=3^(d i+1)*t+v := by omega
        have pos : 0<v := by
          have hx' := units i (by omega)
          rw [pow_succ' 3 (d i),mul_assoc] at old
          omega
        apply ih (by omega) t v pos old
        have hb : (3*v+1)*x k ≤ 3*x i+1 := by rwa [hv,← hs]
        rw [Nat.add_mul,one_mul,mul_assoc] at hb
        omega
      · rw [hc] at eqn
        apply ih (by omega) (2*t) (2*u) (by omega)
        · rw [hs,eqn]; ring
        · rw [hs,mul_assoc]; exact Nat.mul_le_mul_left _ bound
  apply lift k (le_refl k) (x k / 3^(d k+1)) 1 (by decide)
  · have h := Nat.mod_add_div (x k) (3^(d k+1))
    rw [endpoint] at h
    omega
  · simp

/-- There exist arbitrarily large targets in the class of 1 which admit
strict descent, but every such path uses more than D tripling steps. -/
theorem arbitrarily_deep_descent (D L : ℕ) : ∃ n : ℕ, L < n ∧ n%243=1 ∧
    (∃ m : ℕ, 0 < m ∧ ¬ 3 ∣ m ∧ m < n ∧ ReflTransGen Step m n) ∧
    ∀ (x d : ℕ → ℕ) (k : ℕ), d 0=0 → x k=n → x 0<n → ¬ 3 ∣ x 0 →
      (∀ i < k, (x (i+1)=3*x i+1 ∧ d (i+1)=d i+1) ∨
        (x i=2*x (i+1) ∧ d (i+1)=d i)) → D < d k := by
  obtain ⟨h,j,path⟩ := contracting_subprogression (D+5) 1 1 (by decide)
  let u := 3^h*(L+1)+j
  let n := 3^(D+5)*u+1
  have modone (d : ℕ) (hd : d ≤ D+5) (hp : 0 < d) : n % 3^d=1 := by
    obtain ⟨c,hc⟩ := pow_dvd_pow 3 hd
    have he : n=3^d*(c*u)+1 := by dsimp [n]; rw [hc]; ring
    rw [he,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt]
    exact one_lt_pow₀ (by decide) (by omega)
  refine ⟨n,?_,modone 5 (by omega) (by decide),?_,?_⟩
  · have large (a b : ℕ) : b ≤ 3^a*b := by
      have hh : 1 ≤ 3^a := (show 0 < 3^a by positivity)
      simpa only [one_mul] using Nat.mul_le_mul_right b hh
    have ha := large h (L+1)
    have hb := large (D+5) u
    dsimp only [n,u] at *
    omega
  · simpa only [one_mul] using path (L+1)
  · intro x d k _ hk hx hu hw
    by_contra! hle
    have he : x k % 3^(d k+1)=1 := hk ▸ modone _ (by omega) (by omega)
    have bound := depth_obstruction x d k hu hw he
    omega

set_option maxRecDepth 5000 in
/-- Sparse ternary lifting certificate. Each surviving parent lists its three
children in increasing ternary digit order. A zero sends that child to the
next layer. Other entries encode inverse exponents in hexadecimal, least
significant digit first, with a leading 1 as the end marker. -/
theorem descent_frontier (n : ℕ) (hn : ¬ 3 ∣ n)
    (h₁ : n % 31381059609 ∉ [1,17406681503,28439085272])
    (h₂ : n % 31381059609 ∉ [332545379,446754893,1079531051,1287113774,1340264678,2092548938,2140507661,2145189623,
      2441705675,2828594723,2905653668,3771371057,4295194736,5101036439,5230176602,5579333339,
      5627292062,6200666600,6222965252,6374277734,6865952000,7438486001,8485784168,8582506430,
      8630867561,8716961003,8962152134,9066117740,9775935563,10395783122,10991456312,11253858971,
      11381203769,12160698683,12203745404,12733232684,12773095862,14142689303,14336418137,14820029447,
      14916751709,15690529805,16149694829,16286202995,16548605654,16584039590,16881876185,17135115476,
      18264757352,18911180363,19564734695,21248629925,21347719250,21444441512,21501837140,22302517361,
      22483940108,23351921312,23438939585,24205927046,24627595955,24801600236,24854245700,25064002895,
      26150883008,26533067819,26945113928,27004908695,27198353219,27236085530,27313144475,27778686791,
      28341030101,28914907649,29922342638,30034782869,30722869931,30799928876]) :
    ∃ m : ℕ, 0 < m ∧ m < n ∧ ¬ 3 ∣ m ∧ ReflTransGen Step m n := by
  let stops : List ℕ := [1,17406681503,28439085272] ++ [332545379,446754893,1079531051,1287113774,1340264678,2092548938,2140507661,2145189623,
      2441705675,2828594723,2905653668,3771371057,4295194736,5101036439,5230176602,5579333339,
      5627292062,6200666600,6222965252,6374277734,6865952000,7438486001,8485784168,8582506430,
      8630867561,8716961003,8962152134,9066117740,9775935563,10395783122,10991456312,11253858971,
      11381203769,12160698683,12203745404,12733232684,12773095862,14142689303,14336418137,14820029447,
      14916751709,15690529805,16149694829,16286202995,16548605654,16584039590,16881876185,17135115476,
      18264757352,18911180363,19564734695,21248629925,21347719250,21444441512,21501837140,22302517361,
      22483940108,23351921312,23438939585,24205927046,24627595955,24801600236,24854245700,25064002895,
      26150883008,26533067819,26945113928,27004908695,27198353219,27236085530,27313144475,27778686791,
      28341030101,28914907649,29922342638,30034782869,30722869931,30799928876]
  let roots (ls : List (List (ℕ × ℕ × ℕ × ℕ))) :=
    match ls with
    | [] => stops
    | rows :: _ => rows.map Prod.fst
  let probe (S B : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool :=
    Nat.rec (fun _ _ _ => false) (fun _ prev s b code =>
      if code = 1 then decide (s ≤ S ∧ 0 < b ∧ b < B ∧ 3 ∣ s ∧ ¬ 3 ∣ b)
      else
        let w := 2^(code%16)
        let u := w*s/3
        let v := (w*b-1)/3
        decide (3*u=w*s ∧ 3*v+1=w*b) && prev u v (code/16))
  have sound (S B i s b c t : ℕ) (h : probe S B i s b c = true) :
      ∃ m : ℕ, 0 < m ∧ m < S*t+B ∧ ¬ 3 ∣ m ∧ ReflTransGen Step m (s*t+b) := by
    induction i generalizing s b c with
    | zero => contradiction
    | succ i ih =>
      let w := 2^(c%16)
      let u := w*s/3
      let v := (w*b-1)/3
      change (if c=1 then decide (s ≤ S ∧ 0 < b ∧ b < B ∧ 3 ∣ s ∧ ¬ 3 ∣ b)
        else decide (3*u=w*s ∧ 3*v+1=w*b) && probe S B i u v (c/16)) = true at h
      split at h
      · obtain ⟨hs,hp,hl,hd,hu⟩ := of_decide_eq_true h
        exact ⟨s*t+b,by omega,Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right t hs) hl,
          fun d => hu ((Nat.dvd_add_iff_right (dvd_mul_of_dvd_left hd t)).mpr d),.refl⟩
      · obtain ⟨hh,h'⟩ := Bool.and_eq_true_iff.mp h
        obtain ⟨hs,hb⟩ := of_decide_eq_true hh
        obtain ⟨m,hp,hl,hu,path⟩ := ih u v (c/16) h'
        exact ⟨m,hp,hl,hu,path.trans (affine_step s b u v (c%16) t hs hb)⟩
  let test (s : ℕ) (next : List ℕ) (b c : ℕ) :=
    if c=0 then decide (b ∈ next) else probe s b 22 s b c
  let verify : List (List (ℕ × ℕ × ℕ × ℕ)) → ℕ → Bool :=
    List.rec (fun s => decide (s=31381059609)) (fun rows ls prev s =>
      rows.all (fun (b,a,c,d) =>
        test (3*s) (roots ls) b a &&
        test (3*s) (roots ls) (s+b) c &&
        test (3*s) (roots ls) (2*s+b) d) && prev (3*s))
  let G (s b : ℕ) := ∀ t, n=s*t+b →
    ∃ m : ℕ, 0 < m ∧ m < n ∧ ¬ 3 ∣ m ∧ ReflTransGen Step m n
  have certified (ls : List (List (ℕ × ℕ × ℕ × ℕ))) (s : ℕ) (ok : verify ls s=true)
      (b : ℕ) (hb : b ∈ roots ls) (hl : b<s) : G s b := by
    induction ls generalizing s b with
    | nil =>
      have hs : s=31381059609 := of_decide_eq_true ok
      intro t ht
      have hm : n%s=b := by rw [ht,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt hl]
      rw [hs] at hm
      have hu : b ∉ stops := by simpa only [stops,List.mem_append,not_or] using
          (show b ∉ [1,17406681503,28439085272] ∧ b ∉ [332545379,446754893,1079531051,1287113774,1340264678,2092548938,2140507661,2145189623,
      2441705675,2828594723,2905653668,3771371057,4295194736,5101036439,5230176602,5579333339,
      5627292062,6200666600,6222965252,6374277734,6865952000,7438486001,8485784168,8582506430,
      8630867561,8716961003,8962152134,9066117740,9775935563,10395783122,10991456312,11253858971,
      11381203769,12160698683,12203745404,12733232684,12773095862,14142689303,14336418137,14820029447,
      14916751709,15690529805,16149694829,16286202995,16548605654,16584039590,16881876185,17135115476,
      18264757352,18911180363,19564734695,21248629925,21347719250,21444441512,21501837140,22302517361,
      22483940108,23351921312,23438939585,24205927046,24627595955,24801600236,24854245700,25064002895,
      26150883008,26533067819,26945113928,27004908695,27198353219,27236085530,27313144475,27778686791,
      28341030101,28914907649,29922342638,30034782869,30722869931,30799928876] from ⟨hm ▸ h₁,hm ▸ h₂⟩)
      exact (hu hb).elim
    | cons rows ls ih =>
      obtain ⟨checked,rest⟩ := Bool.and_eq_true_iff.mp ok
      obtain ⟨⟨b',a,c,d⟩,hrow,rfl⟩ := List.mem_map.mp hb
      obtain ⟨hac,hd⟩ := Bool.and_eq_true_iff.mp ((List.all_eq_true.mp checked) _ hrow)
      obtain ⟨ha,hc⟩ := Bool.and_eq_true_iff.mp hac
      have child (z code : ℕ) (hz : z<3*s) (h : test (3*s) (roots ls) z code=true) :
          G (3*s) z := by
        dsimp only [test] at h
        split at h
        · exact ih _ rest z (of_decide_eq_true h) hz
        · intro t ht
          rw [ht]
          exact sound _ _ 22 _ _ _ t h
      intro t ht
      change n=s*t+b' at ht
      have hq := Nat.mod_add_div t 3
      have hrem : t%3=0 ∨ t%3=1 ∨ t%3=2 := by omega
      obtain h|h|h := hrem
      · apply child b' a (by change b'<s at hl; omega) ha (t/3)
        rw [ht]; rw [h] at hq; linear_combination s*(-hq)
      · apply child (s+b') c (by change b'<s at hl; omega) hc (t/3)
        rw [ht]; rw [h] at hq; linear_combination s*(-hq)
      · apply child (2*s+b') d (by change b'<s at hl; omega) hd (t/3)
        rw [ht]; rw [h] at hq; linear_combination s*(-hq)
  let layers : List (List (ℕ × ℕ × ℕ × ℕ)) := [
    [ (1,0,0x100034,0x100034),
      (41,0,0x100223,0x100223),
      (122,0,0,0),
      (149,0,0,0),
      (176,0x102023,0x102023,0),
      (203,0,0,0) ],
    [ (1,0,0x1000342,0x1000342),
      (41,0x1020223,0,0x1020223),
      (122,0x1002223,0,0x1002223),
      (365,0,0,0),
      (608,0,0x1000035,0x1000035),
      (149,0x1000423,0x1000423,0),
      (392,0x1003023,0,0x1003023),
      (635,0x1103023,0,0x1103023),
      (662,0x1022023,0x1022023,0),
      (203,0x1010035,0,0x1010035),
      (446,0,0x1010223,0x1010223),
      (689,0,0x1110223,0x1110223) ],
    [ (1,0,0x10003422,0x10003422),
      (770,0,0x10220223,0x10220223),
      (851,0x10202223,0,0x10202223),
      (365,0x10022223,0x10022223,0),
      (1094,0,0,0),
      (1823,0x10000343,0x10000343,0),
      (608,0x10102223,0,0x10102223),
      (1607,0x10200423,0,0x10200423),
      (1121,0x10203023,0x10020423,0x10203023),
      (1364,0x10303023,0,0x10303023),
      (2120,0x10222023,0,0x10222023),
      (932,0x10004223,0x10004223,0),
      (446,0x10210223,0x10210223,0x10010343),
      (689,0x10310223,0x10310223,0) ],
    [ (1,0,0x100032034,0x100032034),
      (770,0,0x100032223,0x100032223),
      (3038,0,0x100020343,0x100020343),
      (4739,0,0x100011235,0x100011235),
      (1094,0,0,0),
      (3281,0,0,0),
      (5468,0x100003423,0,0x100003423),
      (6197,0x101022223,0x101022223,0),
      (2795,0x102102223,0x102102223,0),
      (3794,0x100031035,0x100031035,0),
      (3551,0x100043023,0,0x100043023),
      (4307,0,0x100034023,0x100034023),
      (5306,0,0x100010209,0x100010209),
      (5063,0x100050223,0x100050223,0) ],
    [ (1,0,0x1000320342,0x1000320342),
      (770,0x1000340223,0x1000340223,0),
      (3038,0x1000322223,0,0x1000322223),
      (4739,0x1000203423,0,0x1000203423),
      (1094,0x1000112343,0x1000112343,0),
      (7655,0x1100222223,0,0x1100222223),
      (14216,0,0x1000222223,0x1000222223),
      (3281,0,0x1000032035,0x1000032035),
      (9842,0,0,0),
      (16403,0,0x1000034223,0x1000034223),
      (12029,0x1010222223,0x1010222223,0),
      (19319,0,0x1021022223,0x1021022223),
      (15917,0,0x1022102223,0x1022102223),
      (16916,0x1000320423,0x1000320423,0),
      (10112,0x1020043023,0x1020043023,0),
      (4307,0x1000342023,0,0x1000342023),
      (5306,0,0x1000310343,0x1000310343),
      (18185,0x1020050223,0x1020050223,0) ],
    [ (1,0,0x10001010634,0x10001010634),
      (40136,0,0x10001010823,0x10001010823),
      (22721,0x10001031235,0x10001031235,0),
      (24422,0,0,0),
      (40460,0,0,0),
      (27338,0x10001203423,0x10001203423,0),
      (14216,0x10200222223,0,0x10200222223),
      (3281,0x10002222223,0x10002222223,0),
      (9842,0x10000320343,0,0x10000320343),
      (29525,0,0,0),
      (49208,0,0,0),
      (16403,0,0,0),
      (51395,0x10000022083,0x10000022083,0),
      (19319,0x10001034223,0,0x10001034223),
      (15917,0,0x10003302223,0x10003302223),
      (56282,0x10001010409,0x10001010409,0),
      (49478,0,0x10003300423,0x10003300423),
      (23990,0x10003203223,0,0x10003203223),
      (5306,0,0,0),
      (57551,0x10003104223,0,0x10003104223) ],
    [ (1,0,0x100010106342,0x100010106342),
      (40136,0x100032032223,0x100032032223,0),
      (140819,0x100010108223,0x100010108223,0),
      (24422,0,0x100222022223,0x100222022223),
      (83471,0x100010312343,0x100010312343,0),
      (142520,0,0x100003222223,0x100003222223),
      (40460,0x100010206035,0x100010206035,0),
      (99509,0,0x100002034223,0x100002034223),
      (158558,0x100220222223,0x100220222223,0),
      (145436,0x100040222223,0,0x100040222223),
      (73265,0x102200222223,0,0x102200222223),
      (121379,0,0x102002222223,0x102002222223),
      (68891,0x100022222223,0x100022222223,0),
      (29525,0x100003203423,0x100003203423,0),
      (88574,0,0,0),
      (147623,0x100001010635,0x100001010635,0),
      (49208,0,0x100000342223,0x100000342223),
      (108257,0x110000342223,0x110000342223,0),
      (167306,0x100011232035,0,0x100011232035),
      (16403,0x100000220823,0,0x100000220823),
      (75452,0x100102222223,0x100102222223,0),
      (134501,0x110102222223,0,0x110102222223),
      (169493,0x100010342223,0x100010342223,0),
      (78368,0,0x100033022223,0x100033022223),
      (15917,0x100034102223,0,0x100034102223),
      (174380,0,0x100010106423,0x100010106423),
      (49478,0x100032043023,0x100032043023,0),
      (83039,0,0x100032034023,0x100032034023),
      (5306,0x100003430223,0,0x100003430223),
      (64355,0,0x100010104083,0x100010104083),
      (123404,0x100003204223,0,0x100003204223),
      (116600,0x100032050223,0,0x100032050223) ],
    [ (1,0,0x1000101063422,0x1000101063422),
      (394430,0x1000320340223,0x1000320340223,0),
      (495113,0,0x1000320322223,0x1000320322223),
      (24422,0x1020222022223,0x1020222022223,0),
      (437765,0x1000101082223,0,0x1000101082223),
      (142520,0x1010222022223,0x1010222022223,0x1000000109423),
      (394754,0x1000103123423,0,0x1000103123423),
      (99509,0x1010220222223,0x1010220222223,0x1000022022083),
      (512852,0x1020220222223,0,0x1020220222223),
      (322583,0,0x1020040222223,0x1020040222223),
      (250412,0x1022200222223,0x1022200222223,0x1000000410635),
      (121379,0x1022002222223,0x1022002222223,0),
      (423185,0x1020022222223,0x1020022222223,0),
      (383819,0x1000222222223,0,0x1000222222223),
      (88574,0,0x1000032034223,0x1000032034223),
      (265721,0,0,0),
      (442868,0x1000010106343,0,0x1000010106343),
      (501917,0x1000003422223,0,0x1000003422223),
      (49208,0x1020000342223,0x1000021312343,0x1020000342223),
      (462551,0,0x1030000342223,0x1030000342223),
      (344453,0,0x1000002208223,0x1000002208223),
      (193550,0,0x1000103422223,0x1000103422223),
      (429746,0x1000023203423,0x1020102222223,0x1020102222223),
      (311648,0,0x1030102222223,0x1030102222223),
      (523787,0x1000330222223,0,0x1000330222223),
      (78368,0x1000341022223,0x1000341022223,0),
      (193064,0,0x1000342102223,0x1000342102223),
      (174380,0,0x1000320320423,0x1000320320423),
      (403772,0x1000340043023,0x1000340043023,0),
      (83039,0x1000320342023,0x1000320342023,0),
      (182453,0x1010222230223,0x1010222230223,0),
      (64355,0x1000101064223,0x1000101064223,0),
      (300551,0x1000222230223,0x1000222230223,0x1000022050343),
      (293747,0x1000340050223,0,0x1000340050223) ],
    [ (1,0,0x10001010632034,0x10001010632034),
      (1457312,0,0x10001010632223,0x10001010632223),
      (495113,0,0x10001010620343,0x10001010620343),
      (1087304,0x10002034022223,0,0x10002034022223),
      (969206,0,0x10001010406035,0x10001010406035),
      (926195,0x10000000420329,0,0x10000000420329),
      (1044293,0x10002032222223,0x10002032222223,0),
      (322583,0,0x10001031422223,0x10001031422223),
      (1184261,0x10003202222223,0,0x10003202222223),
      (1486067,0,0x10001032034223,0x10001032034223),
      (915260,0x10000022060343,0x10000022060343,0),
      (88574,0,0x10000014131235,0x10000014131235),
      (265721,0,0,0),
      (797162,0,0,0),
      (1328603,0,0x10000101063423,0x10000101063423),
      (974309,0x10000034222223,0,0x10000034222223),
      (1033358,0,0x10200003422223,0x10200003422223),
      (462551,0x10003022222223,0x10003022222223,0),
      (344453,0x10000000405155,0,0x10000000405155),
      (193550,0,0x10000021222083,0x10000021222083),
      (311648,0x10004102222223,0,0x10004102222223),
      (1055228,0x10001010603423,0,0x10001010603423),
      (1141250,0x10003002422223,0x10003002422223,0),
      (193064,0x10003203302223,0x10003203302223,0),
      (174380,0x10000000433343,0x10000000433343,0),
      (1466654,0,0x10001010643023,0x10001010643023),
      (1145921,0x10001010634023,0x10001010634023,0),
      (1245335,0,0x10000022090223,0x10000022090223),
      (1127237,0x10000000433235,0x10000000433235,0),
      (825188,0x10001010650223,0,0x10001010650223) ],
    [ (1,0,0x100010106320342,0x100010106320342),
      (1457312,0,0x100010106340223,0x100010106340223),
      (495113,0x100010106322223,0x100010106322223,0),
      (2681627,0x100032222022223,0x100032222022223,0),
      (969206,0x100010106203423,0,0x100010106203423),
      (2520518,0,0x100010104060343,0x100010104060343),
      (4232939,0x100032220222223,0,0x100032220222223),
      (322583,0x100032040222223,0x100032040222223,0),
      (2778584,0x100034002222223,0,0x100034002222223),
      (1486067,0x100032022222223,0x100032022222223,0),
      (4103906,0x100010320342223,0x100010320342223,0),
      (88574,0x100000220603423,0,0x100000220603423),
      (265721,0,0x100000320342223,0x100000320342223),
      (1860044,0,0x100000141312343,0x100000141312343),
      (3454367,0x110000320342223,0,0x110000320342223),
      (797162,0x100001010632035,0,0x100001010632035),
      (2391485,0,0,0),
      (3985808,0x100001010634223,0x100001010634223,0),
      (1328603,0x100000342222223,0x100000342222223,0),
      (2568632,0,0x102000034222223,0x102000034222223),
      (1033358,0x102200003422223,0,0x102200003422223),
      (3651197,0x102003022222223,0,0x102003022222223),
      (1938776,0,0x100000212220823,0x100000212220823),
      (193550,0,0x100010106034223,0x100010106034223),
      (1905971,0x102004102222223,0,0x102004102222223),
      (2649551,0x100030024222223,0x100030024222223,0),
      (4329896,0,0x100032033022223,0x100032033022223),
      (3381710,0x100032034102223,0x100032034102223,0),
      (3363026,0,0x100010106320423,0x100010106320423),
      (1466654,0x100032032043023,0,0x100032032043023),
      (4334567,0x100010106342023,0x100010106342023,0),
      (1245335,0x100010342230223,0x100010342230223,0),
      (4315883,0,0x100000004333423,0x100000004333423),
      (2419511,0x100032032050223,0,0x100032032050223) ],
    [ (1,0,0x1000000043331234,0x1000000043331234),
      (1457312,0x1000000043331423,0,0x1000000043331423),
      (10061051,0x1000000043332035,0x1000000043332035,0),
      (12247565,0x1000103123222223,0,0x1000103123222223),
      (5752175,0x100000000023025b,0x100000000023025b,0),
      (2520518,0,0,0),
      (9015908,0x1000002122342223,0,0x1000002122342223),
      (9888521,0x1000000043234223,0,0x1000000043234223),
      (7561553,0,0x1000101062222223,0x1000101062222223),
      (11052005,0,0x1000000041063423,0x1000000041063423),
      (13669844,0,0x1000002122206035,0x1000002122206035),
      (4871543,0,0,0),
      (265721,0x1020000320342223,0,0x1020000320342223),
      (1860044,0,0,0),
      (8237336,0x1000100220603423,0,0x1000100220603423),
      (5580131,0,0x1000003203422223,0x1000003203422223),
      (2391485,0x1000010106320343,0x1000010106320343,0),
      (7174454,0,0,0),
      (11957423,0,0,0),
      (13551746,0,0x1000001204122209,0x1000001204122209),
      (10894541,0x1000000010505543,0x1000000010505543,0),
      (2568632,0x1000002131234223,0x1000002131234223,0),
      (5816327,0,0x1000310222222223,0x1000310222222223),
      (8434166,0,0x1000002123422223,0x1000002123422223),
      (1938776,0,0,0),
      (193550,0x1000000000270635,0,0x1000000000270635),
      (6688940,0,0x1000300214222223,0x1000300214222223),
      (12215489,0x1000000043312343,0x1000000043312343,0),
      (4329896,0,0x1000000043342223,0x1000000043342223),
      (12947648,0,0x1000101063302223,0x1000101063302223),
      (3363026,0,0x1000000043310435,0x1000000043310435),
      (6249623,0x1000000043335023,0,0x1000000043335023),
      (13900505,0x1000101063203223,0,0x1000101063203223),
      (10811273,0,0x1000103123204223,0x1000103123204223),
      (4315883,0,0,0),
      (7202480,0x1000101063104223,0x1000101063104223,0) ],
    [ (1,0,0x10000000433312342,0x10000000433312342),
      (15806219,0x10001010632032223,0x10001010632032223,0),
      (38758865,0x10000000433314223,0x10000000433314223,0),
      (26596472,0x10001010822022223,0,0x10001010822022223),
      (34449989,0x10000000433320343,0,0x10000000433320343),
      (2520518,0x10000101062034223,0x10000101062034223,0),
      (16869425,0,0x10000320340222223,0x10000320340222223),
      (31218332,0x100000000023025a3,0,0x100000000023025a3),
      (23364815,0x10001010820222223,0,0x10001010820222223),
      (24237428,0,0x10001010640222223,0x10001010640222223),
      (7561553,0x10003203202222223,0x10003203202222223,0),
      (11052005,0x10001010622222223,0,0x10001010622222223),
      (13669844,0x10000000410634223,0,0x10000000410634223),
      (4871543,0x10000021222060343,0x10000021222060343,0),
      (19220450,0x10000103203422223,0x10000103203422223,0),
      (33569357,0,0x10022002222222223,0x10022002222222223),
      (14614628,0,0x10220000320342223,0x10220000320342223),
      (1860044,0,0x10000002206034223,0x10000002206034223),
      (16208951,0x10020022222222223,0,0x10020022222222223),
      (30557858,0x10000000405152035,0x10000000405152035,0),
      (22586243,0x10002022222222223,0,0x10002022222222223),
      (5580131,0x10200003203422223,0x10200003203422223,0),
      (31089299,0x10000032034222223,0x10000032034222223,0),
      (7174454,0,0x10000101063203423,0x10000101063203423),
      (21523361,0,0,0),
      (35872268,0x10000000043331235,0,0x10000000043331235),
      (11957423,0x11000010106342223,0x11000010106342223,0),
      (26306330,0,0x10000012041222083,0x10000012041222083),
      (40655237,0,0x10000010106342223,0x10000010106342223),
      (13551746,0,0x10000000105055423,0x10000000105055423),
      (39592355,0,0x10000021312342223,0x10000021312342223),
      (31266446,0x10003102222222223,0x10003102222222223,0),
      (5816327,0x10200310222222223,0,0x10200310222222223),
      (8434166,0x10003203022222223,0,0x10003203022222223),
      (1938776,0,0x10000341022222223,0x10000341022222223),
      (16287683,0x10000000002706343,0,0x10000000002706343),
      (30636590,0x10000101060342223,0,0x10000101060342223),
      (14542457,0,0x10000000433123423,0x10000000433123423),
      (6688940,0,0x10003204102222223,0x10003204102222223),
      (40913303,0x10000000433422223,0,0x10000000433422223),
      (4329896,0x10001010633022223,0x10001010633022223,0),
      (12947648,0x10001010634102223,0,0x10001010634102223),
      (3363026,0x10000000433312423,0,0x10000000433312423),
      (20598530,0x10001010632043023,0x10001010632043023,0),
      (28249412,0,0x10001010632034023,0x10001010632034023),
      (10811273,0,0x10001010603430223,0x10001010603430223),
      (4315883,0x10000101063430223,0x10000101063430223,0),
      (18664790,0,0x10000000433104343,0x10000000433104343),
      (33013697,0,0x10000101063204223,0x10000101063204223),
      (35900294,0x10001010632050223,0,0x10001010632050223) ],
    [ (1,0,0x100000000027322208,0x100000000027322208),
      (101899661,0x100000000027322343,0x100000000027322343,0),
      (124852307,0,0x100000000023028209,0x100000000023028209),
      (69643193,0x100000000027082223,0x100000000027082223,0),
      (77496710,0,0,0),
      (88613960,0,0x100000342220222223,0x100000342220222223),
      (16869425,0x100000120204220823,0,0x100000120204220823),
      (74265053,0,0,0),
      (66411536,0x100000000029123423,0,0x100000000029123423),
      (24237428,0,0x100000000027520343,0x100000000027520343),
      (93654995,0x100000004332034223,0,0x100000004332034223),
      (54098726,0x100000000027222083,0x100000000027222083,0),
      (56716565,0,0,0),
      (90964985,0,0,0),
      (105313892,0x101022002222222223,0x101022002222222223,0),
      (33569357,0,0x100000120402208223,0x100000120402208223),
      (14614628,0x100030022222222223,0x100030022222222223,0),
      (1860044,0,0x101020022222222223,0x101020022222222223),
      (59255672,0,0x100000000012130e23,0x100000000012130e23),
      (116651300,0,0,0),
      (65632964,0x100000005110252343,0,0x100000005110252343),
      (91673573,0x100000004122208223,0x100000004122208223,0),
      (117182741,0,0x100000001050552035,0x100000001050552035),
      (7174454,0,0,0),
      (21523361,0,0,0),
      (64570082,0,0,0),
      (107616803,0,0x100000000433312343,0x100000000433312343),
      (78918989,0,0x100000101063422223,0x100000101063422223),
      (98050865,0,0x100000110014523423,0x100000110014523423),
      (26306330,0,0,0),
      (40655237,0,0x102000010106342223,0x102000010106342223),
      (13551746,0,0,0),
      (39592355,0,0x100000002031024635,0x100000002031024635),
      (117359888,0x100000004106320343,0x100000004106320343,0),
      (48863048,0x100000004342222223,0,0x100000004342222223),
      (51480887,0,0x100000004323203423,0x100000004323203423),
      (1938776,0,0x100000100232603423,0x100000100232603423),
      (59334404,0,0,0),
      (73683311,0x100022221022222223,0x100022221022222223,0),
      (14542457,0,0,0),
      (6688940,0,0x100000000029422223,0x100000000029422223),
      (83960024,0x100000000027331235,0,0x100000000027331235),
      (90423338,0,0x100000000027323423,0x100000000027323423),
      (55994369,0,0x100010106300242223,0x100010106300242223),
      (46409747,0,0,0),
      (106691972,0,0x100010106300240423,0x100010106300240423),
      (28249412,0x100000004333123223,0,0x100000004333123223),
      (10811273,0x100000000027064223,0x100000000027064223,0),
      (90409325,0x100000120412241423,0,0x100000120412241423),
      (18664790,0,0,0),
      (33013697,0x100000320342230223,0,0x100000320342230223),
      (78947015,0x100000004331044223,0,0x100000004331044223) ],
    [ (1,0,0x1000000000273222082,0x1000000000273222082),
      (360179987,0x1000000043331232223,0x1000000043331232223,0),
      (124852307,0,0x1000000000273223423,0x1000000000273223423),
      (327923519,0,0x1000101062034022223,0x1000101062034022223),
      (77496710,0x1000010106342022223,0,0x1000010106342022223),
      (206636873,0x1000000004333142223,0x1000000004333142223,0),
      (335777036,0x1000000000230282083,0x1000000000230282083,0),
      (88613960,0x1020000342220222223,0x1020000342220222223,0),
      (146009588,0x1000002206032222223,0x1000002206032222223,0),
      (74265053,0x1000000004333203423,0x1000000004333203423,0),
      (203405216,0x1000000000230270635,0x1000000000230270635,0),
      (332545379,0,0x1000010106340222223,0x1000010106340222223),
      (195551699,0,0x1000101062032222223,0x1000101062032222223),
      (24237428,0x1000000043332222223,0,0x1000000043332222223),
      (222795158,0x1000101063202222223,0,0x1000101063202222223),
      (312379052,0,0x1000000043320342223,0x1000000043320342223),
      (56716565,0x1000010106222222223,0x1000010106222222223,0),
      (185856728,0x1000000000272220823,0x1000000000272220823,0),
      (314996891,0,0x1000034200222222223,0x1000034200222222223),
      (90964985,0x1000000000270632035,0x1000000000270632035,0),
      (220105148,0,0x1000034002222222223,0x1000034002222222223),
      (349245311,0x1000000004106342223,0,0x1000000004106342223),
      (363594218,0x1021022002222222223,0,0x1021022002222222223),
      (33569357,0x1000203202222222223,0x1000203202222222223,0),
      (272894954,0,0x1020030022222222223,0x1020030022222222223),
      (1860044,0x1021020022222222223,0,0x1021020022222222223),
      (59255672,0x1000002203422222223,0,0x1000002203422222223),
      (116651300,0x1000000000230320495,0,0x1000000000230320495),
      (245791463,0x1000032022222222223,0x1000032022222222223,0),
      (374931626,0,0x1000000212220603423,0x1000000212220603423),
      (194773127,0x1000000020328222223,0x1000000020328222223,0),
      (349953899,0,0x1000300222222222223,0x1000300222222222223),
      (117182741,0,0x1000000041222082223,0x1000000041222082223),
      (7174454,0x1000000320342222223,0,0x1000000320342222223),
      (136314617,0x1000000010505520343,0,0x1000000010505520343),
      (265454780,0x1100000320342222223,0x1100000320342222223,0),
      (21523361,0x1000001010632034223,0,0x1000001010632034223),
      (150663524,0x1000001204122206035,0,0x1000001204122206035),
      (279803687,0x1100001010632034223,0x1100001010632034223,0),
      (64570082,0x1000000000027322209,0,0x1000000000027322209),
      (193710245,0,0,0),
      (322850408,0x1000000004333123423,0x1000000004333123423,0),
      (107616803,0x1000001010634222223,0,0x1000001010634222223),
      (78918989,0x1020000101063422223,0,0x1020000101063422223),
      (98050865,0x1000102222222222223,0x1000102222222222223,0),
      (26306330,0x1000000001050554223,0x1000000001050554223,0),
      (155446493,0x1000000040511025235,0x1000000040511025235,0),
      (284586656,0,0x1002000034222222223,0x1002000034222222223),
      (40655237,0x1022000010106342223,0x1022000010106342223,0),
      (13551746,0x1002200003422222223,0,0x1002200003422222223),
      (142691909,0x1000000213123422223,0x1000000213123422223,0),
      (271832072,0x1000000020310246343,0x1000000020310246343,0),
      (39592355,0x1000000041063203423,0,0x1000000041063203423),
      (375640214,0x1000000043422222223,0x1000000043422222223,0),
      (178003211,0,0x1000320310222222223,0x1000320310222222223),
      (51480887,0x1000101063022222223,0x1000101063022222223,0),
      (1938776,0x1000002207022222223,0,0x1000002207022222223),
      (59334404,0x1000000000230258035,0,0x1000000000230258035),
      (188474567,0x1000032033022222223,0x1000032033022222223,0),
      (317614730,0,0x1000000004331234223,0x1000000004331234223),
      (331963637,0,0x1020022221022222223,0x1020022221022222223),
      (14542457,0,0x1000000000273312343,0x1000000000273312343),
      (143682620,0x1000032034102222223,0,0x1000032034102222223),
      (272822783,0x1000000004334222223,0x1000000004334222223,0),
      (6688940,0x1000101064102222223,0,0x1000101064102222223),
      (213100187,0,0x1000000000273234223,0x1000000000273234223),
      (90423338,0x1000101063002422223,0,0x1000101063002422223),
      (55994369,0x1000101063203302223,0x1000101063203302223,0),
      (46409747,0x1000010106320320423,0,0x1000010106320320423),
      (175549910,0x1000000000273224143,0,0x1000000000273224143),
      (304690073,0x1000010106320343023,0x1000010106320343023,0),
      (106691972,0,0x1000000043331243023,0x1000000043331243023),
      (157389575,0x1000000043331234023,0,0x1000000043331234023),
      (269091599,0x1000000043312350223,0,0x1000000043312350223),
      (219549488,0,0x1000000010505550223,0x1000000010505550223),
      (18664790,0x1000010106320350223,0x1000010106320350223,0),
      (147804953,0,0x1000000004333124223,0x1000000004333124223),
      (276945116,0,0x1000000000273224035,0x1000000000273224035),
      (162153860,0,0x1020000320342230223,0x1020000320342230223),
      (208087178,0x1000000043331250223,0x1000000043331250223,0) ],
    [ (1,0,0x10000000002732220822,0x10000000002732220822),
      (1135020965,0x10000000433312340223,0x10000000433312340223,0),
      (124852307,0x10000000433312322223,0,0x10000000433312322223),
      (327923519,0,0x10001010632222022223,0x10001010632222022223),
      (464917199,0,0x10000034222222022223,0x10000034222222022223),
      (981477851,0x10000032034222022223,0x10000001050510260343,0x10000032034222022223),
      (1110618014,0x10000000002732234223,0,0x10000000002732234223),
      (863454938,0x10220000342220222223,0x10220000342220222223,0),
      (920850566,0,0x10001032034220222223,0x10001032034220222223),
      (849106031,0x10000032034220222223,0x10000001010225092035,0x10000032034220222223),
      (978246194,0x10000000002302820823,0,0x10000000002302820823),
      (332545379,0,0x10000034222220222223,0x10000034222220222223),
      (195551699,0,0x10001010632220222223,0x10001010632220222223),
      (411657917,0x10001010632040222223,0x10001010632040222223,0),
      (610215647,0x10001010634002222223,0x10001010634002222223,0),
      (312379052,0x10001010632022222223,0x10001010632022222223,0),
      (831557543,0x10002222200222222223,0x10002222200222222223,0x10000001050523203423),
      (960697706,0x10000000433203422223,0x10000000433203422223,0),
      (314996891,0x10102222200222222223,0,0x10102222200222222223),
      (865805963,0x10000000002722208223,0,0x10000000002722208223),
      (220105148,0,0x10102222002222222223,0x10102222002222222223),
      (736665800,0x10002222002222222223,0x10000001050202712343,0x10002222002222222223),
      (751014707,0x10221022002222222223,0x10221022002222222223,0x10000002033020271235),
      (808410335,0,0x10003222002222222223,0x10003222002222222223),
      (272894954,0x10220030022222222223,0x10220030022222222223,0),
      (389280533,0,0x10221020022222222223,0x10221020022222222223),
      (446676161,0x10003220022222222223,0,0x10003220022222222223),
      (504071789,0x10000000002706320343,0x10000000002706320343,0),
      (1020632441,0,0x10102220022222222223,0x10102220022222222223),
      (374931626,0x10002220022222222223,0x10002220022222222223,0x10000001030262206035),
      (969614105,0,0x10003202022222222223,0x10003202022222222223),
      (349953899,0x10200300222222222223,0,0x10200300222222222223),
      (117182741,0x10003002222222222223,0x10003002222222222223,0),
      (394594943,0x10000001042032603423,0x10200000320342222223,0x10200000320342222223),
      (523735106,0,0x10000000412220822223,0x10000000412220822223),
      (1040295758,0x10300000320342222223,0,0x10300000320342222223),
      (408943850,0x10200001010632034223,0x10000000023002706343,0x10200001010632034223),
      (538084013,0x10000000105055203423,0,0x10000000105055203423),
      (1054644665,0x10300001010632034223,0x10300001010632034223,0),
      (451990571,0x10000010106320342223,0,0x10000010106320342223),
      (193710245,0x10000000000273222083,0x10000000000273222083,0),
      (581130734,0,0,0),
      (968551223,0x10000000043331234223,0,0x10000000043331234223),
      (1097691386,0x10000010106342222223,0x10000010106342222223,0),
      (495037292,0x10200001010634222223,0,0x10200001010634222223),
      (466339478,0x10220000101063422223,0x10220000101063422223,0),
      (872891843,0,0x10200102222222222223,0x10200102222222222223),
      (801147308,0x10102000034222222223,0x10000001030425232035,0x10102000034222222223),
      (930287471,0x10000000203102463423,0,0x10000000203102463423),
      (284586656,0,0x10202000034222222223,0x10202000034222222223),
      (815496215,0x10003000034222222223,0x10003000034222222223,0x10000000024030262209),
      (400972235,0x10202200003422222223,0,0x10202200003422222223),
      (917532887,0x10102200003422222223,0x10102200003422222223,0x10000001050252320343),
      (1046673050,0x10000000410632034223,0x10000000410632034223,0),
      (427012844,0,0x10000000434222222223,0x10000000434222222223),
      (1150481192,0x10003203102222222223,0,0x10003203102222222223),
      (178003211,0x10003400310222222223,0,0x10003400310222222223),
      (826321865,0x10003203203022222223,0,0x10003203203022222223),
      (389359265,0x10001034221022222223,0x10001034221022222223,0),
      (446754893,0,0x10000000002733123423,0x10000000002733123423),
      (963315545,0x10002222221022222223,0,0x10002222221022222223),
      (317614730,0x10000001010227222083,0x10000034221022222223,0x10000034221022222223),
      (331963637,0x10220022221022222223,0x10000000000107400495,0x10220022221022222223),
      (14542457,0x10000000002732342223,0x10000000002732342223,0),
      (531103109,0,0x10002222222102222223,0x10002222222102222223),
      (1047663761,0x10000034222102222223,0x10000001010225055423,0x10000034222102222223),
      (394109429,0,0x10003203204102222223,0x10003203204102222223),
      (213100187,0x10001010630024222223,0x10001010630024222223,0),
      (477843827,0x10001010632033022223,0x10001010632033022223,0),
      (830835347,0,0x10001010632034102223,0x10001010632034102223),
      (433830236,0x10000010106342223023,0x10000010106342223023,0x10000001050510252423),
      (562970399,0x10000000433312320423,0x10000000433312320423,0),
      (1079531051,0,0x10000032034222223023,0x10000032034222223023),
      (106691972,0x10001010632032043023,0x10001010632032043023,0),
      (544810064,0,0x10000000433312342023,0x10000000433312342023),
      (656512088,0,0x10000000433422230223,0x10000000433422230223),
      (219549488,0x10000021312342230223,0,0x10000021312342230223),
      (793505768,0,0x10000032034222230223,0x10000032034222230223),
      (147804953,0x10000010106342230223,0x10000010106342230223,0x10000001010225061543),
      (276945116,0x10000000002732241423,0x10000000002732241423,0),
      (162153860,0x10000002031024202635,0x10220000320342230223,0x10220000320342230223),
      (982928156,0x10001010632032050223,0,0x10001010632032050223) ],
    [ (1,0,0x100000000027322206034,0x100000000027322206034),
      (3459543899,0x100000000027322206223,0,0x100000000027322206223),
      (1287113774,0,0x100000000023028006343,0x100000000023028006343),
      (327923519,0,0x100000004333203222223,0x100000004333203222223),
      (464917199,0x100000001050554022223,0x100000001050554022223,0),
      (2272879481,0,0x100000000023024024635,0x100000000023024024635),
      (3187977872,0x100031022222220222223,0,0x100031022222220222223),
      (920850566,0,0x100000002031024822223,0x100000002031024822223),
      (2140507661,0,0,0),
      (332545379,0,0x100000001050552222223,0x100000001050552222223),
      (195551699,0x100000000027331422223,0,0x100000000027331422223),
      (2736180851,0x100000000023028342223,0,0x100000000023028342223),
      (2934738581,0x100000004333122222223,0,0x100000004333122222223),
      (2636901986,0x100000000027323203423,0,0x100000000027323203423),
      (3285220640,0,0x100000000023027222083,0x100000000023027222083),
      (1477258358,0x100000220800222222223,0x100000220800222222223,0),
      (2028067430,0x100000000023025602209,0x100000000023025602209,0),
      (220105148,0x100000220602222222223,0,0x100000220602222222223),
      (808410335,0x100000002035422222223,0,0x100000002035422222223),
      (2597417888,0x100032030022222222223,0,0x100032030022222222223),
      (389280533,0x100033020022222222223,0,0x100033020022222222223),
      (1608937628,0x100000002034060342223,0x100000002034060342223,0),
      (2828594723,0,0,0),
      (1020632441,0x100000001071234222223,0x100000001071234222223,0),
      (969614105,0x100000000028131234223,0,0x100000000028131234223),
      (1512215366,0x100000004320342222223,0x100000004320342222223,0),
      (2441705675,0,0x100000000024073123423,0x100000000024073123423),
      (523735106,0,0x100000002031024632035,0x100000002031024632035),
      (2202557225,0x101010022222222222223,0,0x101010022222222222223),
      (1700345480,0,0x100000000022202600809,0x100000000022202600809),
      (3379167599,0x100000222222222222223,0,0x100000222222222222223),
      (1614252038,0x102000010106320342223,0,0x102000010106320342223),
      (2518233179,0,0x100000101063203422223,0x100000101063203422223),
      (581130734,0,0x100000000002732220823,0x100000000002732220823),
      (1743392201,0,0,0),
      (2905653668,0,0,0),
      (2130812690,0x100000001111422410635,0x100000001111422410635,0),
      (3422214320,0x100000001050510252343,0x100000001050510252343,0),
      (1657298759,0x100000004122206034223,0x100000004122206034223,0),
      (2790862412,0x100030000342222222223,0,0x100030000342222222223),
      (872891843,0x100000002032603422223,0,0x100000002032603422223),
      (2092548938,0,0,0),
      (284586656,0x100000001063422222223,0,0x100000001063422222223),
      (1563233702,0,0x100020310222222222223,0x100020310222222222223),
      (3371195984,0x100000000027020271235,0,0x100000000027020271235),
      (427012844,0,0x100000000027222060343,0x100000000027222060343),
      (2312742659,0,0x100000000027312342223,0x100000000027312342223),
      (1340264678,0,0x100010106310222222223,0x100010106310222222223),
      (1988583332,0x100000000027342222223,0x100000000027342222223,0),
      (2713882199,0x100000002035008222223,0,0x100000002035008222223),
      (446754893,0,0,0),
      (2125577012,0x100000220402422222223,0,0x100000220402422222223),
      (2339065391,0x100000000023028206035,0,0x100000000023028206035),
      (531103109,0,0x100000220603302222223,0x100000220603302222223),
      (394109429,0x100000004333302222223,0,0x100000004333302222223),
      (2537623121,0x100000000023026032823,0,0x100000000023026032823),
      (2802366761,0x100000000027322422223,0x100000000027322422223,0),
      (830835347,0x100000004333123302223,0x100000004333123302223,0),
      (2887493333,0x100000000027322205035,0,0x100000000027322205035),
      (1079531051,0,0x100000001050552035023,0x100000001050552035023),
      (2431214906,0,0x100000000027322415023,0x100000000027322415023),
      (544810064,0x100000000027322208023,0x100000000027322208023,0),
      (656512088,0x100000004333203204223,0,0x100000004333203204223),
      (1381810955,0,0x100000212220603204223,0x100000212220603204223),
      (793505768,0,0x100000001050554004223,0x100000001050554004223),
      (2601468050,0x100000000023024024329,0,0x100000000023024024329),
      (2145189623,0,0x100000004333123104223,0x100000004333123104223) ],
    [ (1,0,0x1000000000273222060342,0x1000000000273222060342),
      (6946328300,0x1000000000273222080223,0,0x1000000000273222080223),
      (1287113774,0,0x1000000000273222062223,0x1000000000273222062223),
      (327923519,0x1000000043331422022223,0x1000000043331422022223,0),
      (7438486001,0,0x1000002131234222022223,0x1000002131234222022223),
      (2272879481,0x1000000000230280063423,0,0x1000000000230280063423),
      (6674762273,0x1020031022222220222223,0,0x1020031022222220222223),
      (920850566,0x1000000041063420222223,0,0x1000000041063420222223),
      (2140507661,0,0x1000010106320340222223,0x1000010106320340222223),
      (5627292062,0,0x1000000000230240246343,0x1000000000230240246343),
      (9114076463,0x1000000000027322342223,0x1000000000027322342223,0),
      (332545379,0,0x1000002131234220222223,0x1000002131234220222223),
      (3682336100,0x1000000043331420222223,0,0x1000000043331420222223),
      (6222965252,0,0x1000000043331240222223,0x1000000043331240222223),
      (6421522982,0x1000101063203202222223,0,0x1000101063203202222223),
      (6123686387,0x1000000043331222222223,0,0x1000000043331222222223),
      (3285220640,0x1000000000273232034223,0x1000000000273232034223,0),
      (8450827160,0x1000103422200222222223,0,0x1000103422200222222223),
      (9001636232,0x1000000000230272220823,0x1000000000230272220823,0),
      (3706889549,0x1000103422002222222223,0x1000103422002222222223,0),
      (4295194736,0,0x1000101082002222222223,0x1000101082002222222223),
      (6084202289,0x1000340030022222222223,0x1000340030022222222223,0),
      (3876064934,0x1000341020022222222223,0,0x1000341020022222222223),
      (8582506430,0,0x1000101080022222222223,0x1000101080022222222223),
      (2828594723,0,0x1000000000230256022083,0x1000000000230256022083),
      (6315379124,0x1000000000027222082223,0x1000000000027222082223,0),
      (9802163525,0x1000032032022222222223,0x1000032032022222222223,0),
      (7994201243,0x1000103420022222222223,0x1000103420022222222223,0),
      (4456398506,0x1000101062022222222223,0,0x1000101062022222222223),
      (8485784168,0,0x1000320300222222222223,0x1000320300222222222223),
      (2441705675,0,0x1000000043203422222223,0x1000000043203422222223),
      (523735106,0x1000000000240731234223,0x1000000000240731234223,0),
      (5689341626,0x1021010022222222222223,0,0x1021010022222222222223),
      (1700345480,0x1000000020310246320343,0,0x1000000020310246320343),
      (6865952000,0,0x1020000222222222222223,0x1020000222222222222223),
      (5101036439,0,0x1022000010106320342223,0x1022000010106320342223),
      (2518233179,0x1020000101063203422223,0x1020000101063203422223,0),
      (581130734,0x1000001010632034222223,0x1000001010632034222223,0),
      (1743392201,0x1000000000027322208223,0,0x1000000000027322208223),
      (5230176602,0,0,0),
      (8716961003,0,0x1000000000027322206035,0x1000000000027322206035),
      (2905653668,0,0x1000000011114224106343,0x1000000011114224106343),
      (6392438069,0x1000000000433312342223,0x1000000000433312342223,0),
      (9879222470,0x1100000000433312342223,0x1100000000433312342223,0),
      (9104381492,0x1000000010505102523423,0,0x1000000010505102523423),
      (10395783122,0,0x1000000041222060342223,0x1000000041222060342223),
      (8630867561,0,0x1000300003422222222223,0x1000300003422222222223),
      (6277646813,0x1020030000342222222223,0x1020030000342222222223,0),
      (4359676244,0x1000320102222222222223,0,0x1000320102222222222223),
      (2092548938,0,0x1000000004106320342223,0x1000000004106320342223),
      (5579333339,0,0x1002003102222222222223,0x1002003102222222222223),
      (9066117740,0,0x1000000000270202712343,0x1000000000270202712343),
      (3771371057,0,0x1000322000034222222223,0x1000322000034222222223),
      (1563233702,0x1020020310222222222223,0x1020020310222222222223,0),
      (6857980385,0x1000000000272220603423,0x1000000000272220603423,0),
      (427012844,0x1000000000273123422223,0x1000000000273123422223,0),
      (2312742659,0x1000101063102222222223,0,0x1000101063102222222223),
      (1340264678,0,0x1000320320310222222223,0x1000320320310222222223),
      (8962152134,0,0x1000101063203022222223,0x1000101063203022222223),
      (6200666600,0,0x1000101060341022222223,0x1000101060341022222223),
      (446754893,0,0x1000000000230282060343,0x1000000000230282060343),
      (3933539294,0x1000000000027323422223,0x1000000000027323422223,0),
      (7420323695,0x1000010106341022222223,0x1000010106341022222223,0),
      (5612361413,0x1000103203421022222223,0x1000103203421022222223,0),
      (5825849792,0x1000000000230260328223,0,0x1000000000230260328223),
      (531103109,0x1000103203422102222223,0,0x1000103203422102222223),
      (3880893830,0x1000101063204102222223,0x1000101063204102222223,0),
      (6024407522,0x1000000000273224222223,0x1000000000273224222223,0),
      (9775935563,0,0x1000000043331233022223,0x1000000043331233022223),
      (7804404149,0x1000000043331234102223,0,0x1000000043331234102223),
      (6374277734,0,0x1000000000273222060423,0x1000000000273222060423),
      (1079531051,0,0x1000000041222082223023,0x1000000041222082223023),
      (2431214906,0x1000000043331232043023,0x1000000043331232043023,0),
      (7518378866,0x1000000000273222082023,0x1000000000273222082023,0),
      (4143296489,0x1000000000273234230223,0x1000000000273234230223,0),
      (1381810955,0x1000000041063203430223,0x1000000041063203430223,0),
      (793505768,0x1000000041222082230223,0,0x1000000041222082230223),
      (6088252451,0x1000000000273222050343,0,0x1000000000273222050343),
      (2145189623,0,0x1000000043331232050223,0x1000000043331232050223) ] ]
  by_cases hr : n%243 ∈ [1,41,122,149,176,203]
  · exact certified layers 243 (by decide +kernel) (n%243) hr (by omega) (n/243) (by omega)
  · exact descent n hn hr

/-- An unbounded family of explicit exclusion tests. If a large enough power
of 3 divides 2^(e+1)*n+1, a single run of forward tripling steps followed by
e halvings already gives strict descent. -/
theorem descent_of_tripling_divisor (n e k : ℕ) (hk : 0 < k) (hs : 2^e ≤ 3^k)
    (hd : 3^(k+1) ∣ 2^(e+1)*n+1) :
    ∃ m : ℕ, 0 < m ∧ m < n ∧ ¬ 3 ∣ m ∧ ReflTransGen Step m n := by
  have peel (i x : ℕ) (h : 3^(i+1) ∣ 2*x+1) : ∃ m : ℕ,
      0 < m ∧ ¬ 3 ∣ m ∧ ReflTransGen Step m x ∧ 2*x+1=3^i*(2*m+1) := by
    induction i generalizing x with
    | zero =>
      change 3 ∣ 2*x+1 at h
      exact ⟨x,by omega,by omega,.refl,by simp⟩
    | succ i ih =>
      obtain ⟨c,hc⟩ := h
      rw [pow_succ' 3 (i+1),mul_assoc] at hc
      let y := x/3
      have hy : x=3*y+1 := by dsimp [y]; omega
      have hh : 2*y+1=3^(i+1)*c := by omega
      obtain ⟨m,hp,hu,path,he⟩ := ih y ⟨c,hh⟩
      refine ⟨m,hp,hu,path.tail (Or.inl hy),?_⟩
      rw [pow_succ' 3 i,mul_assoc,← he]; omega
  rw [pow_succ' 2 e,mul_assoc] at hd
  obtain ⟨m,hp,hu,path,he⟩ := peel k (2^e*n) hd
  refine ⟨m,hp,?_,hu,path.trans (halve_pow e n)⟩
  by_contra! hle
  have hb := Nat.mul_le_mul hs hle
  have hg : 1 < 3^k := one_lt_pow₀ (by decide) (by omega)
  have ha : 3^k*(2*m+1)=2*(3^k*m)+3^k := by ring
  omega

/-- For the complete valuation bands v₃(n−1)=22,23,24, one word gives the
predecessor explicitly. Its 22 tripling steps are padded by j return steps. -/
theorem central_bands (j t : ℕ) (hj : j ≤ 2) (ht : ¬ 3 ∣ t) :
    let m := 2^34*4^j*t
    let n := 3^(22+j)*t+1
    0 < m ∧ m < n ∧ ¬ 3 ∣ m ∧ ReflTransGen Step m n := by
  have core (v : ℕ) : ReflTransGen Step (2^34*v) (3^22*v+1) := by
    let word : List ℕ := [4,3,8,1,8,0,5,3,0,0,0,0,2,0,0,0,0,0,0,0,0,0]
    let state (i : ℕ) := (word.take i).foldl (fun (p : ℕ × ℕ) (e : ℕ) =>
      (2^e*p.1/3,(2^e*p.2-1)/3)) (3^22,1)
    have cert : ∀ i : Fin 22, let e := word[i.val]!
        3*(state (i.val+1)).1=2^e*(state i).1 ∧
        3*(state (i.val+1)).2+1=2^e*(state i).2 := by decide +kernel
    have path (i : ℕ) (hi : i ≤ 22) : ReflTransGen Step
        ((state i).1*v+(state i).2) (3^22*v+1) := by
      induction i with
      | zero => exact .refl
      | succ i ih =>
        obtain ⟨hs,hb⟩ := cert ⟨i,by omega⟩
        exact (affine_step _ _ _ _ _ v hs hb).trans (ih (by omega))
    have endstate : state 22=(2^34,0) := by decide +kernel
    simpa only [endstate,add_zero] using path 22 (by decide)
  have pad (i v : ℕ) : ReflTransGen Step (4^i*v+1) (3^i*v+1) := by
    induction i generalizing v with
    | zero => exact .refl
    | succ i ih =>
      have step := affine_step (3^(i+1)) 1 (3^i*4) 1 2 v (by ring) (by decide)
      rw [pow_succ 4,mul_assoc]
      rw [mul_assoc] at step
      exact (ih (4*v)).trans step
  have compare : 2^34*4^j<3^(22+j) := by interval_cases j <;> decide
  have hp : 0<t := by omega
  have hu : ¬ 3 ∣ 2^34*4^j*t := by
    intro h
    rcases Nat.prime_three.dvd_mul.mp h with h | h
    · rcases Nat.prime_three.dvd_mul.mp h with h | h
      · exact (by decide : ¬ 3 ∣ 2^34) h
      · exact (by decide : ¬ 3 ∣ 4) (Nat.prime_three.dvd_of_dvd_pow h)
    · exact ht h
  refine ⟨by positivity,by have := Nat.mul_le_mul_right t compare.le; omega,hu,?_⟩
  have link := pad j (3^22*t)
  have he : 4^j*(3^22*t)+1=3^22*(4^j*t)+1 := by ring
  rw [he] at link
  rw [mul_assoc]
  convert (core (4^j*t)).trans link using 2; ring

/-- A surviving target congruent to 1 modulo 3^22 must in fact be 1
modulo 3^25 if it has no strict descent. -/
theorem central_refinement (n : ℕ) (hr : n%31381059609=1) (hh : n%847288609443≠1) :
    ∃ m : ℕ, 0 < m ∧ m < n ∧ ¬ 3 ∣ m ∧ ReflTransGen Step m n := by
  let r := n/31381059609
  have useBand (j t : ℕ) (hj : j ≤ 2) (ht : ¬ 3 ∣ t) (he : n=3^(22+j)*t+1) :
      ∃ m : ℕ, 0 < m ∧ m < n ∧ ¬ 3 ∣ m ∧ ReflTransGen Step m n := by
    rw [he]
    exact ⟨_,central_bands j t hj ht⟩
  by_cases h₀ : 3 ∣ r
  · by_cases h₁ : 3 ∣ r/3
    · apply useBand 2 (r/9) (by decide) (by dsimp [r] at *; omega)
      norm_num; dsimp [r] at *; omega
    · apply useBand 1 (r/3) (by decide) h₁
      norm_num; dsimp [r] at *; omega
  · apply useBand 0 r (by decide) h₀
    norm_num; dsimp [r] at *; omega

/-- The three isolated surviving residues from the old classes 1, 41 and 176. -/
def H1 : Prop := ∀ n : ℕ, 1000000 < n →
  (n % 847288609443 = 1 ∨ n % 31381059609 ∈ [17406681503,28439085272]) →
  (∀ e k : ℕ, 0 < k → 2^e ≤ 3^k → ¬ 3^(k+1) ∣ 2^(e+1)*n+1) →
  ∃ m : ℕ, 0 < m ∧ m < n ∧ ¬ 3 ∣ m ∧ ReflTransGen Step m n

/-- The surviving lifts from the old classes 122, 149 and 203. -/
def H2 : Prop := ∀ n : ℕ, 1000000 < n → n % 31381059609 ∈ [332545379,446754893,1079531051,1287113774,1340264678,2092548938,2140507661,2145189623,
      2441705675,2828594723,2905653668,3771371057,4295194736,5101036439,5230176602,5579333339,
      5627292062,6200666600,6222965252,6374277734,6865952000,7438486001,8485784168,8582506430,
      8630867561,8716961003,8962152134,9066117740,9775935563,10395783122,10991456312,11253858971,
      11381203769,12160698683,12203745404,12733232684,12773095862,14142689303,14336418137,14820029447,
      14916751709,15690529805,16149694829,16286202995,16548605654,16584039590,16881876185,17135115476,
      18264757352,18911180363,19564734695,21248629925,21347719250,21444441512,21501837140,22302517361,
      22483940108,23351921312,23438939585,24205927046,24627595955,24801600236,24854245700,25064002895,
      26150883008,26533067819,26945113928,27004908695,27198353219,27236085530,27313144475,27778686791,
      28341030101,28914907649,29922342638,30034782869,30722869931,30799928876] →
  (∀ e k : ℕ, 0 < k → 2^e ≤ 3^k → ¬ 3^(k+1) ∣ 2^(e+1)*n+1) →
  ∃ m : ℕ, 0 < m ∧ m < n ∧ ¬ 3 ∣ m ∧ ReflTransGen Step m n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a125731.main := by
  intro h1 h2 n hn hu
  have hr : ∃ k, n ∈ reach k := by
    apply reach_of_descent n _ n hn (le_refl n) hu
    intro x hx _ hunit
    by_cases small : x ≤ 1000000
    · by_cases he : x%243 ∈ [1,41,122,149,176,203]
      · exact exceptional_below _ hx small he
      · exact descent _ hunit he
    by_cases passes : ∀ e k : ℕ, 0 < k → 2^e ≤ 3^k → ¬ 3^(k+1) ∣ 2^(e+1)*x+1
    · by_cases a : x % 31381059609 ∈ [1,17406681503,28439085272]
      · rcases List.mem_cons.mp a with h | h
        · by_cases deep : x%847288609443=1
          · exact h1 x (by omega) (Or.inl deep) passes
          · exact central_refinement x h deep
        · exact h1 x (by omega) (Or.inr h) passes
      by_cases b : x % 31381059609 ∈ [332545379,446754893,1079531051,1287113774,1340264678,2092548938,2140507661,2145189623,
        2441705675,2828594723,2905653668,3771371057,4295194736,5101036439,5230176602,5579333339,
        5627292062,6200666600,6222965252,6374277734,6865952000,7438486001,8485784168,8582506430,
        8630867561,8716961003,8962152134,9066117740,9775935563,10395783122,10991456312,11253858971,
        11381203769,12160698683,12203745404,12733232684,12773095862,14142689303,14336418137,14820029447,
        14916751709,15690529805,16149694829,16286202995,16548605654,16584039590,16881876185,17135115476,
        18264757352,18911180363,19564734695,21248629925,21347719250,21444441512,21501837140,22302517361,
        22483940108,23351921312,23438939585,24205927046,24627595955,24801600236,24854245700,25064002895,
        26150883008,26533067819,26945113928,27004908695,27198353219,27236085530,27313144475,27778686791,
        28341030101,28914907649,29922342638,30034782869,30722869931,30799928876]
      · exact h2 x (by omega) b passes
      exact descent_frontier x hunit a b
    · push Not at passes
      obtain ⟨e,k,hk,hs,hd⟩ := passes
      exact descent_of_tripling_divisor x e k hk hs hd
  simp [a, hr]

end OMA.R_oeis_a125731_R1
