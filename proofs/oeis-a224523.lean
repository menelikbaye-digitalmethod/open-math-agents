import OMAStatements.S_oeis_a224523

-- Conjecture: Vladimir Shevelev (OEIS A224523). Lean statement: Sudharsan Rajendiran.
-- Elementary proof formalization: Hermes for @my-other-github-account.

namespace A224523proof
private theorem box_unique {A B C r s u v : ℕ}
    (h : (A*r).Coprime (B*s)) (h' : (A*u).Coprime (B*v))
    (hd : C ∣ A*r+B*s) (hd' : C ∣ A*u+B*v)
    (hsmall : r*v<C) (hsmall' : u*s<C) (hb : 0<B*s) :
    A*r+B*s = A*u+B*v := by
  have hcA : C.Coprime A := by
    apply Nat.Coprime.coprime_dvd_right (dvd_mul_right A r)
    apply Nat.Coprime.coprime_dvd_left hd
    simpa using h.symm
  have hcB : C.Coprime B := by
    apply Nat.Coprime.coprime_dvd_right (dvd_mul_right B s)
    apply Nat.Coprime.coprime_dvd_left hd
    simpa using h
  have hm := (Nat.modEq_zero_iff_dvd.mpr hd).mul_right (B*v)
  have hm' := (Nat.modEq_zero_iff_dvd.mpr hd').mul_right (B*s)
  have he := hm.trans (by simpa using hm'.symm)
  have he' : A*B*(r*v) + B*s*(B*v) ≡ A*B*(u*s) + B*s*(B*v) [MOD C] := by
    convert he using 1 <;> ring
  have heq := (Nat.ModEq.cancel_left_of_coprime (hcA.mul_right hcB) (he'.add_right_cancel' _)).eq_of_lt_of_lt hsmall hsmall'
  have cross : A*r*(B*v)=A*u*(B*s) := by linear_combination A*B*heq
  have bd : B*s = B*v := Nat.dvd_antisymm (h.symm.dvd_of_dvd_mul_left (cross ▸ dvd_mul_left _ _)) (h'.symm.dvd_of_dvd_mul_left (cross.symm ▸ dvd_mul_left _ _))
  rw [← bd] at cross ⊢
  rw [Nat.eq_of_mul_eq_mul_right hb cross]
private def primes (q : ℕ) := (Finset.range q).filter Nat.Prime
private def val {q : ℕ} (e : ↥(primes q) → ℕ) := ∏ p, p.val ^ e p
private theorem val_pos {q : ℕ} (e : ↥(primes q) → ℕ) : 0 < val e := by
  apply Finset.prod_pos
  intro p _
  exact pow_pos (Finset.mem_filter.mp p.property).2.pos _
private theorem val_add {q : ℕ} (e f : ↥(primes q) → ℕ) :
    val (fun p ↦ e p + f p) = val e * val f := by simp [val, pow_add, Finset.prod_mul_distrib]
private theorem exp_le {q K : ℕ} (e : ↥(primes q) → ℕ) (h : val e ≤ 2^K) (p : ↥(primes q)) : e p ≤ K := by
  apply (Nat.pow_le_pow_iff_right (by decide : 1<2)).1
  calc 2^e p ≤ p.val ^ e p := Nat.pow_le_pow_left (Finset.mem_filter.mp p.property).2.two_le _
       _ ≤ val e := Nat.le_of_dvd (val_pos e) (Finset.dvd_prod_of_mem _ (Finset.mem_univ p))
       _ ≤ _ := h
private def remV {q : ℕ} (t : ℕ) (e : ↥(primes q) → ℕ) := val (fun p ↦ e p % t)
private def coarse {q : ℕ} (t : ℕ) (d : ↥(primes q) → ℕ) := val (fun p ↦ t * d p)
private theorem splitV {q t : ℕ} (e : ↥(primes q) → ℕ) :
    coarse t (fun p ↦ e p / t) * remV t e = val e := by
  rw [mul_comm, coarse, remV, ← val_add]; simp [Nat.mod_add_div]
private theorem rem_le {q t : ℕ} (ht : 0<t) (e : ↥(primes q) → ℕ) : remV t e ≤ 2^((q+1)*q*t) := by
  have hq : (primes q).card ≤ q := by simpa [primes] using Finset.card_filter_le (s := Finset.range q) Nat.Prime
  calc remV t e ≤ ∏ _p : ↥(primes q), (2^(q+1))^t := by
         unfold remV val
         apply Finset.prod_le_prod (by intros; omega)
         intro p _
         have hp := Finset.mem_range.mp (Finset.mem_filter.mp p.property).1
         have h2 : q+1 < 2^(q+1) := Nat.lt_two_pow_self
         exact (Nat.pow_le_pow_left (by omega : p.val ≤ 2^(q+1)) _).trans (Nat.pow_le_pow_right (by positivity) (Nat.mod_lt _ ht).le)
       _ = 2^((q+1)*t*(primes q).card) := by simp [pow_mul]
       _ ≤ _ := Nat.pow_le_pow_right (by decide) (by nlinarith [Nat.mul_le_mul_left ((q+1)*t) hq])
private def D (q : ℕ) := 4*(q+1)^2
private abbrev Key (q : ℕ) := ↥(primes q) → Fin (2*D q + 1)
private def key {q t : ℕ} (ht : 0<t) (e : ↥(primes q) → ℕ) (he : val e ≤ 2^(2*D q*t)) : Key q :=
  fun p ↦ ⟨e p / t, (Nat.div_lt_iff_lt_mul ht).2 (by have := exp_le e he p; nlinarith)⟩
private theorem coarse_key {q t : ℕ} (ht : 0<t) {e f : ↥(primes q) → ℕ} {he hf} (h : key ht e he = key ht f hf) : coarse t (fun p ↦ e p / t) = coarse t (fun p ↦ f p / t) := by
  congr 1; funext p; exact congrArg Fin.val (congrFun h p)
private theorem unique_height {q t : ℕ} (ht : 0<t) (a b c u v w : ↥(primes q) → ℕ)
    (h : (val a).Coprime (val b)) (h' : (val u).Coprime (val v))
    (hs : val a + val b = val c) (hs' : val u + val v = val w)
    (hlo : 2^(D q*t) ≤ val c) {ha hb hc hu hv hw}
    (ka : key ht a ha = key ht u hu) (kb : key ht b hb = key ht v hv) (kc : key ht c hc = key ht w hw) : val c = val w := by
  let C := coarse t (fun p ↦ c p / t)
  have sp (e : ↥(primes q) → ℕ) := splitV (t:=t) e
  have su := sp u; rw [← coarse_key ht ka] at su
  have sv := sp v; rw [← coarse_key ht kb] at sv
  have sw := sp w; rw [← coarse_key ht kc] at sw
  have hm (e f : ↥(primes q) → ℕ) : remV t e * remV t f < C := by
    by_contra! bad
    have hh := Nat.mul_le_mul (Nat.le_trans bad (Nat.mul_le_mul (rem_le ht e) (rem_le ht f))) (rem_le ht c)
    change coarse t _ * remV t c ≤ _ at hh
    rw [sp c, ← pow_add, ← pow_add] at hh
    have := (Nat.pow_le_pow_iff_right (by decide : 1<2)).1 (hlo.trans hh)
    unfold D at this
    nlinarith [Nat.zero_le ((q+1)*t)]
  rw [← sp a, ← sp b] at h hs
  rw [← su, ← sv] at h' hs'
  rw [← hs, ← hs']
  apply box_unique h h' (C:=C)
  · rw [hs, ← sp c]; exact dvd_mul_right _ _
  · rw [hs', ← sw]; exact dvd_mul_right _ _
  · exact hm _ _
  · exact hm _ _
  · rw [sp b]; exact val_pos b
private theorem missing (q : ℕ) : ∃ H : ℕ, 1 < H ∧ ¬ ∃ a b c : ↥(primes q) → ℕ,
    (val a).Coprime (val b) ∧ val a + val b = val c ∧ H ≤ val c ∧ val c ≤ 2*H := by
  classical
  by_contra! bad
  let K := Key q × Key q × Key q
  let M := Fintype.card K
  let t := 2*(M+1)
  have ht : 0<t := by dsimp [t]; omega
  have hd : 1 ≤ D q := by change 0 < 4*(q+1)^2; positivity
  let E (i : Fin (M+1)) := D q*t+2*i.val
  have low i : 1 < 2^(E i) := Nat.one_lt_two_pow (by dsimp [E]; positivity)
  have ex i := bad _ (low i)
  choose a b c cop add lo hi using ex
  have cap i : val (c i) ≤ 2^(2*D q*t) := by
    calc val (c i) ≤ 2*2^(E i) := hi i
         _ = 2^(E i+1) := by ring
         _ ≤ _ := by
           apply Nat.pow_le_pow_right (by decide)
           have hdt := Nat.mul_le_mul_right t hd
           have hii := i.isLt
           dsimp [E,t] at *; nlinarith
  have ac i : val (a i) ≤ 2^(2*D q*t) := by have := add i; have := cap i; omega
  have bc i : val (b i) ≤ 2^(2*D q*t) := by have := add i; have := cap i; omega
  let sig (i : Fin (M+1)) : K := (key ht _ (ac i),key ht _ (bc i),key ht _ (cap i))
  obtain ⟨i,j,hn,hij⟩ := Fintype.exists_ne_map_eq_of_card_lt sig (by simp [M])
  have eqv : val (c i) = val (c j) := unique_height (ha:=ac i) (hb:=bc i) (hc:=cap i) (hu:=ac j) (hv:=bc j) (hw:=cap j) ht (a i) (b i) (c i) (a j) (b j) (c j) (cop i) (cop j) (add i) (add j)
    ((Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)).trans (lo i))
    (congrArg Prod.fst hij) (congrArg (fun z : K ↦ z.2.1) hij) (congrArg (fun z : K ↦ z.2.2) hij)
  have sep {i j : Fin (M+1)} (h : i<j) : val (c i) < val (c j) := by
    calc val (c i) ≤ 2*2^(E i) := hi i
         _ = 2^(E i+1) := by ring
         _ < 2^(E j) := by apply Nat.pow_lt_pow_right (by decide); dsimp [E]; have : i.val<j.val := h; omega
         _ ≤ _ := lo j
  rcases lt_or_gt_of_ne hn with h|h
  · exact (sep h).ne eqv
  · exact (sep h).ne eqv.symm
open OMA.S_oeis_a224523
private theorem rep (q m : ℕ) : ∃ e : ↥(primes q) → ℕ, val e = smoothPart q m := by
  refine ⟨fun p ↦ m.factorization p.val, ?_⟩
  rw [val, Finset.prod_coe_sort (primes q) (fun p : ℕ ↦ p ^ m.factorization p)]
  symm
  unfold smoothPart
  apply Finset.prod_subset
  · intro p hp
    obtain ⟨hp,lt⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr lt,(Nat.mem_primeFactors.mp hp).1⟩
  · intro p hp hn
    have lt := Finset.mem_range.mp (Finset.mem_filter.mp hp).1
    by_cases hz : m=0
    · simp [hz]
    · have nd : ¬p ∣ m := fun h ↦ hn (Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨(Finset.mem_filter.mp hp).2,h,hz⟩,lt⟩)
      simp [Nat.factorization_eq_zero_of_not_dvd nd]
private theorem part_dvd {m q : ℕ} (hm : m ≠ 0) : smoothPart q m ∣ m := by
  conv_rhs => rw [Nat.prod_primeFactors_pow_factorization hm]
  exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)
private theorem solve (n : ℕ) : ∃ N P : ℕ, 0 < P ∧ ∀ k, N ≤ k → f n (k + P) = f n k := by
  classical
  let q := Nat.nth Nat.Prime (n-1)
  obtain ⟨H,hH,bar⟩ := missing q
  let g := f n
  have step (k : ℕ) : g (k+2) = smoothPart q (g (k+1)+g k) := by simp only [g,q,f]
  have pos (k : ℕ) : 0<g (k+1) := by
    cases k with
    | zero => change 0<1; decide
    | succ k => obtain ⟨e,he⟩ := rep q (g (k+1)+g k); rw [step,← he]; exact val_pos e
  have cop (k : ℕ) : (g (k+1)).Coprime (g k) := by
    induction k with
    | zero => exact Nat.coprime_one_left _
    | succ k ih => rw [step]; apply Nat.Coprime.coprime_dvd_left (part_dvd (by have := pos k; omega)); simpa using ih.symm
  have repr (k : ℕ) : ∃ e : ↥(primes q) → ℕ, val e = g (k+1) := by
    cases k with
    | zero => exact ⟨fun _ ↦ 0,by simp [val,g,f]⟩
    | succ k => rw [step]; apply rep
  have bound (k : ℕ) : g k < H ∧ g (k+1) < H := by
    induction k with
    | zero => change 0<H ∧ 1<H; omega
    | succ k ih =>
      refine ⟨ih.2,?_⟩
      have hd : g (k+2) ∣ g (k+1)+g k := step k ▸ part_dvd (by have := pos k; omega)
      obtain ⟨d,hd⟩ := hd
      by_contra! big
      have less : d ≤ 1 := by by_contra! h; nlinarith [ih.1, ih.2, Nat.mul_le_mul_left (g (k+2)) (show 2 ≤ d from by omega)]
      have one : d=1 := by
        have nz : d ≠ 0 := by rintro rfl; simp only [mul_zero] at hd; have := pos k; omega
        omega
      rw [one,mul_one] at hd
      cases k with
      | zero => change 1+0 = g 2 at hd; change H ≤ g 2 at big; omega
      | succ k =>
        obtain ⟨a,ha⟩ := repr (k+1); obtain ⟨b,hb⟩ := repr k; obtain ⟨c,hc⟩ := repr (k+2)
        apply bar; refine ⟨a,b,c,?_⟩; rw [ha,hb,hc]; exact ⟨cop _,hd,big,hd ▸ (Nat.add_le_add ih.2.le ih.1.le |>.trans (by omega))⟩
  let st (k : ℕ) : Fin H × Fin H := (⟨_,(bound k).1⟩,⟨_,(bound k).2⟩)
  obtain ⟨i,j,hij,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin (H*H+1) ↦ st i) (by simp)
  wlog lt : i<j generalizing i j
  · exact this j i hij.symm eq.symm (lt_of_le_of_ne (le_of_not_gt lt) hij.symm)
  have iter (l : ℕ) : g (i.val+l)=g (j.val+l) ∧ g (i.val+l+1)=g (j.val+l+1) := by
    induction l with
    | zero => exact ⟨congrArg (fun z : Fin H × Fin H ↦ z.1.val) eq,congrArg (fun z : Fin H × Fin H ↦ z.2.val) eq⟩
    | succ l ih => exact ⟨ih.2,by change g (i.val+l+2) = g (j.val+l+2); rw [step,step,ih.1,ih.2]⟩
  refine ⟨i,j.val-i.val,by omega,?_⟩
  intro k hk
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hk
  convert (iter l).1.symm using 2; omega

end A224523proof
theorem OMA.solution : type_of% @OMA.S_oeis_a224523.main := fun n _ ↦ A224523proof.solve n
