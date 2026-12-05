import OMAStatements.S_oeis_a085780
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
Write T(i) for the ith triangular number. At scale M = b^8, use the products
T(i) T(j) with 1 ≤ i ≤ b and M/i ≤ j < 2 floor(M/i), with integer division
at both endpoints. These rows contain about M log b entries in total.

If two rows with coefficients A < B intersect, then their indices give odd
integers U and V satisfying A(U² - 1) = B(V² - 1). Compare two intersections
(U,V) and (W,Z) with V < Z. The positive cross product WV - UZ is at least
one, forcing Z - V ≥ 2 b³. Thus one bin of width b³ holds at most one
common product for a fixed pair of rows. The losses from all pairs are O(M).
The upper bound follows by counting all index pairs with bounded product.
-/

open Finset OMA.S_oeis_a085780

namespace TriangularProducts

lemma twice_tri (i : ℕ) : 2 * triangular i = i * (i + 1) := by
  unfold triangular
  have h : Even (i * (i + 1)) := Nat.even_mul_succ_self i
  exact Nat.mul_div_cancel' h.two_dvd

lemma tri_le_sq (i : ℕ) : triangular i ≤ i ^ 2 := by
  have := twice_tri i
  cases i with
  | zero => decide
  | succ k => nlinarith

lemma tri_strict : StrictMono triangular := by
  apply strictMono_nat_of_lt_succ
  intro i
  have h := twice_tri i
  have k := twice_tri (i+1)
  nlinarith

lemma tri_pos {i : ℕ} (hi : 0 < i) : 0 < triangular i :=
  tri_strict hi

lemma tri_odd_square (i : ℕ) : (2*i+1)^2 = 8*triangular i+1 := by
  have := twice_tri i
  nlinarith

def row (b i : ℕ) : Finset ℕ :=
  (Ico (b^8 / i) (2 * (b^8 / i))).image (fun j => triangular i * triangular j)

lemma row_card (b i : ℕ) (hi : 0 < i) : (row b i).card = b^8 / i := by
  unfold row
  rw [card_image_of_injOn, Nat.card_Ico]
  · omega
  · intro j _ k _ heq
    exact tri_strict.injective (Nat.eq_of_mul_eq_mul_left (tri_pos hi) heq)

lemma row_bounds {b i j : ℕ} (hi : 0 < i) (hib : i ≤ b)
    (hj : j ∈ Ico (b^8 / i) (2 * (b^8 / i))) :
    b^7 ≤ j ∧ j ≤ 2*b^8 ∧ i*j ≤ 2*b^8 := by
  obtain ⟨h₁,h₂⟩ := mem_Ico.mp hj
  refine ⟨le_trans ((Nat.le_div_iff_mul_le hi).2 ?_) h₁, ?_, ?_⟩
  · calc b^7 * i ≤ b^7 * b := Nat.mul_le_mul_left _ hib
         _ = b^8 := by ring
  · have := Nat.div_le_self (b^8) i
    omega
  · calc
      i*j ≤ i * (2*(b^8/i)) := Nat.mul_le_mul_left _ h₂.le
      _ = 2*((b^8/i)*i) := by ring
      _ ≤ 2*b^8 := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)

-- Distinct integral points on the same quadratic have distinct rational slopes.
-- The difference of the two cross products is then at least one.
lemma separation {A B U V W Z b : ℕ}
    (ha : 0 < A) (hab : A < B) (hb : B ≤ b^2) (hbase : 32 ≤ b)
    (hV : b^7 ≤ V) (hW : b^7 ≤ W) (hZ : V < Z)
    (hmax : Z + V ≤ 10*b^8)
    (h₁ : A*U^2+B = B*V^2+A) (h₂ : A*W^2+B = B*Z^2+A) :
    2*b^3 ≤ Z-V := by
  by_contra! hsmall
  have hsub : B-A + A = B := Nat.sub_add_cancel hab.le
  have hzsub : Z-V + V = Z := Nat.sub_add_cancel hZ.le
  have heq : A*(W*V)^2 + (B-A)*V^2 = A*(U*Z)^2 + (B-A)*Z^2 := by
    zify at h₁ h₂ hsub ⊢
    linear_combination (V:ℤ)^2 * h₂ - (Z:ℤ)^2 * h₁ + ((V:ℤ)^2-(Z:ℤ)^2)*hsub
  have hpos : (B-A)*V^2 < (B-A)*Z^2 :=
    Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hZ (by decide)) (by omega)
  have hcross : U*Z < W*V := by
    by_contra! hle
    have := Nat.mul_le_mul_left A (Nat.pow_le_pow_left hle 2)
    omega
  have hg : U*Z + 1 ≤ W*V := hcross
  have jump : A*(U*Z)^2 + W*V ≤ A*(W*V)^2 := by
    have hd := Nat.mul_le_mul_right (W*V) hg
    have hn := Nat.mul_le_mul_left (U*Z) hcross.le
    have hm := Nat.mul_le_mul_left A (show (U*Z)^2+W*V ≤ (W*V)^2 by nlinarith)
    have hw := Nat.mul_le_mul_right (W*V) (show 1 ≤ A by omega)
    nlinarith only [hm,hw]
  have hdiff : (B-A)*Z^2 = (B-A)*V^2 + (B-A)*(Z-V)*(Z+V) := by
    rw [← hzsub] at *
    simp
    ring
  have hlo : b^14 ≤ W*V := by
    calc b^14 = b^7 * b^7 := by ring
         _ ≤ W*V := Nat.mul_le_mul hW hV
  have hhi : (B-A)*(Z-V)*(Z+V) ≤ 20*b^13 := by
    calc
      _ ≤ (b^2)*(2*b^3)*(10*b^8) :=
        Nat.mul_le_mul (Nat.mul_le_mul (le_trans (Nat.sub_le ..) hb) hsmall.le) hmax
      _ = _ := by ring
  have hbig : 20*b^13 < b^14 := by
    calc 20*b^13 < b*b^13 := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
         _ = _ := by ring
  omega

lemma distinguished_bin {b i k u v w z : ℕ}
    (hb : 32 ≤ b) (hi : 0 < i) (hik : i < k) (hk : k ≤ b)
    (hw : w ∈ Ico (b^8/i) (2*(b^8/i)))
    (hv : v ∈ Ico (b^8/k) (2*(b^8/k))) (hz : z ∈ Ico (b^8/k) (2*(b^8/k)))
    (hx : triangular i * triangular u = triangular k * triangular v)
    (hy : triangular i * triangular w = triangular k * triangular z)
    (hvz : v < z) : v / b^3 ≠ z / b^3 := by
  intro eqbin
  have hbpos : 0 < b := by omega
  have hcube : 0 < b^3 := by positivity
  have vs := row_bounds (by omega : 0 < k) hk hv
  have zs := row_bounds (by omega : 0 < k) hk hz
  have ws := row_bounds hi (by omega : i ≤ b) hw
  have hsep := separation (A := triangular i) (B := triangular k)
    (U := 2*u+1) (V := 2*v+1) (W := 2*w+1) (Z := 2*z+1)
    (tri_pos hi) (tri_strict hik) ((tri_le_sq k).trans (Nat.pow_le_pow_left hk 2)) hb
    (by omega) (by omega) (by omega) (by
      have : 0 < b^8 := by positivity
      omega)
    (by rw [tri_odd_square,tri_odd_square]; nlinarith only [hx])
    (by rw [tri_odd_square,tri_odd_square]; nlinarith only [hy])
  have ev := Nat.mod_add_div v (b^3)
  have ez := Nat.mod_add_div z (b^3)
  rw [← eqbin] at ez
  have qle : b^3*(v/b^3) ≤ v := by
    simpa [Nat.mul_comm] using Nat.div_mul_le_self v (b^3)
  have mv := Nat.mod_lt v hcube
  have mz := Nat.mod_lt z hcube
  omega

noncomputable def indexFor (b i m : ℕ) : ℕ := by
  classical
  exact if h : ∃ j ∈ Ico (b^8/i) (2*(b^8/i)), triangular i * triangular j = m
  then h.choose else 0

lemma index_spec {b i m : ℕ} (h : m ∈ row b i) :
    indexFor b i m ∈ Ico (b^8/i) (2*(b^8/i)) ∧
      triangular i * triangular (indexFor b i m) = m := by
  have hex := mem_image.mp h
  unfold indexFor
  rw [dif_pos hex]
  exact hex.choose_spec

lemma intersection_bound {b i k : ℕ} (hb : 32 ≤ b) (hi : 0 < i) (hik : i < k) (hk : k ≤ b) :
    ((row b i) ∩ (row b k)).card ≤ 2*b^5+1 := by
  classical
  let bin := fun m => indexFor b k m / b^3
  have hbpos : 0 < b := by omega
  have hcube : 0 < b^3 := by positivity
  rw [← card_range (2*b^5+1)]
  apply card_le_card_of_injOn bin
  · intro m hm
    obtain ⟨hv,_⟩ := index_spec (mem_inter.mp hm).2
    have bound := (row_bounds (by omega : 0 < k) hk hv).2.1
    apply mem_range.mpr
    apply (Nat.div_lt_iff_lt_mul hcube).2
    calc indexFor b k m ≤ 2*b^8 := bound
         _ < 2*b^8+b^3 := by omega
         _ = _ := by ring
  · have ordered : ∀ {m t : ℕ}, m ∈ row b i ∩ row b k → t ∈ row b i ∩ row b k →
          indexFor b k m < indexFor b k t → bin m ≠ bin t := by
      intro m t hm ht hlt
      obtain ⟨_,eu⟩ := index_spec (mem_inter.mp hm).1
      obtain ⟨hv,ev⟩ := index_spec (mem_inter.mp hm).2
      obtain ⟨hw,ew⟩ := index_spec (mem_inter.mp ht).1
      obtain ⟨hz,ez⟩ := index_spec (mem_inter.mp ht).2
      exact distinguished_bin hb hi hik hk hw hv hz (eu.trans ev.symm) (ew.trans ez.symm) hlt
    intro m hm t ht eqbin
    have same : indexFor b k m = indexFor b k t := by
      rcases lt_trichotomy (indexFor b k m) (indexFor b k t) with h | h | h
      · exact (ordered hm ht h eqbin).elim
      · exact h
      · exact (ordered ht hm h eqbin.symm).elim
    have e₁ := (index_spec (mem_inter.mp hm).2).2
    have e₂ := (index_spec (mem_inter.mp ht).2).2
    exact e₁.symm.trans ((congrArg (fun j => triangular k * triangular j) same).trans e₂)

lemma union_loss {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Finset α) (f : α → Finset β) (K : ℕ)
    (h : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (f i ∩ f j).card ≤ K) :
    ∑ i ∈ s, (f i).card ≤ (s.biUnion f).card + s.card^2*K := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hrec := ih (fun a ha j hj => h a (mem_insert_of_mem ha) j (mem_insert_of_mem hj))
    have hint : (f i ∩ s.biUnion f).card ≤ s.card*K := by
      rw [inter_biUnion]
      calc
        _ ≤ ∑ j ∈ s, (f i ∩ f j).card := card_biUnion_le
        _ ≤ ∑ _j ∈ s, K := by
          apply sum_le_sum
          intro j hj
          exact h i (mem_insert_self ..) j (mem_insert_of_mem hj) (fun heq => hi (heq ▸ hj))
        _ = _ := by simp
    have hu := card_union_add_card_inter (f i) (s.biUnion f)
    rw [sum_insert hi, biUnion_insert, card_insert_of_notMem hi]
    nlinarith only [hrec,hint,hu,Nat.zero_le (s.card*K),Nat.zero_le K]


-- Summing the row lengths gives a truncated harmonic sum.
lemma floor_harmonic (M b : ℕ) :
    (M:ℝ) * (harmonic b : ℝ) ≤ (∑ i ∈ Icc 1 b, M/i : ℕ) + (b:ℝ) ∧
    ((∑ i ∈ Icc 1 b, M/i : ℕ) : ℝ) ≤ (M:ℝ) * (harmonic b : ℝ) := by
  classical
  rw [harmonic_eq_sum_Icc, Rat.cast_sum, Finset.mul_sum, Nat.cast_sum]
  simp only [Rat.cast_inv, Rat.cast_natCast, ← div_eq_mul_inv]
  constructor
  · calc
      ∑ i ∈ Icc 1 b, (M:ℝ)/i ≤ ∑ i ∈ Icc 1 b, (((M/i:ℕ):ℝ)+1) := by
        apply sum_le_sum
        intro i hi
        have ip := (mem_Icc.mp hi).1
        apply (div_le_iff₀ (show (0:ℝ) < i by exact_mod_cast (show 0 < i by omega))).2
        have h := Nat.mod_add_div M i
        have hmod := Nat.mod_lt M (show 0 < i by omega)
        have hn : M ≤ (M/i + 1)*i := by
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (M/i) i]
          omega
        exact_mod_cast hn
      _ = _ := by simp [sum_add_distrib]
  · apply sum_le_sum
    intro i hi
    have ip := (mem_Icc.mp hi).1
    apply (le_div_iff₀ (show (0:ℝ) < i by exact_mod_cast (show 0 < i by omega))).2
    exact_mod_cast Nat.div_mul_le_self M i

lemma count_mono : Monotone count := by
  classical
  intro x y hxy
  apply card_le_card
  intro m hm
  obtain ⟨hm,hw⟩ := mem_filter.mp hm
  exact mem_filter.mpr ⟨mem_range.mpr (by have := mem_range.mp hm; omega), hw⟩

lemma lower_at (b : ℕ) (hb : 32 ≤ b) :
    (b:ℝ)^8 * Real.log b ≤ (count (4*b^16) : ℝ) + 2*(b:ℝ)^8 := by
  classical
  let s := Icc 1 b
  have hint : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ((row b i) ∩ (row b j)).card ≤ 2*b^5+1 := by
    intro i hi j hj hne
    obtain ⟨hi',hi''⟩ := mem_Icc.mp hi
    obtain ⟨hj',hj''⟩ := mem_Icc.mp hj
    rcases lt_or_gt_of_ne hne with h | h
    · exact intersection_bound hb hi' h hj''
    · rw [inter_comm]
      exact intersection_bound hb hj' h hi''
  have hunion : (s.biUnion (row b)).card ≤ count (4*b^16) := by
    apply card_le_card
    intro m hm
    obtain ⟨i,hi,hm⟩ := mem_biUnion.mp hm
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hm
    have bounds := row_bounds (mem_Icc.mp hi).1 (mem_Icc.mp hi).2 hj
    have hy : triangular i * triangular j ≤ 4*b^16 := by
      calc _ ≤ i^2 * j^2 := Nat.mul_le_mul (tri_le_sq i) (tri_le_sq j)
           _ = (i*j)^2 := by ring
           _ ≤ (2*b^8)^2 := Nat.pow_le_pow_left bounds.2.2 2
           _ = _ := by ring
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), i,j,rfl⟩
  have hrec := union_loss s (row b) (2*b^5+1) hint
  have hs : s.card = b := by simp [s]
  have hr : (∑ i ∈ s, (row b i).card) = ∑ i ∈ s, b^8/i :=
    sum_congr rfl (fun i hi => row_card b i (mem_Icc.mp hi).1)
  rw [hr, hs] at hrec
  have hb1 : 1 ≤ b := by omega
  have bpow : b ≤ b^7 := Nat.le_self_pow (by decide) _
  have cost : b^2*(2*b^5+1) + b ≤ 2*b^8 := by
    have h2 : b^2 ≤ b^7 := Nat.pow_le_pow_right hb1 (by decide)
    have h3 := Nat.mul_le_mul_right (b^7) (show 4 ≤ 2*b by omega)
    nlinarith only [h2,bpow,h3]
  have hc : (∑ i ∈ s, b^8/i) + b ≤ count (4*b^16) + 2*b^8 := by omega
  have hh := (floor_harmonic (b^8) b).1
  have hlog : Real.log (b:ℝ) ≤ (harmonic b:ℝ) := by
    simpa using log_le_harmonic_floor (b:ℝ) (by positivity)
  calc
    _ ≤ (b:ℝ)^8 * (harmonic b:ℝ) := mul_le_mul_of_nonneg_left hlog (by positivity)
    _ ≤ ((∑ i ∈ s, b^8/i : ℕ):ℝ) + b := by simpa [s] using hh
    _ ≤ _ := by exact_mod_cast hc


-- Counting all positive index pairs gives the matching upper bound.
lemma coarse_upper (M x : ℕ) (hs : 4*x ≤ M^2) :
    (count x : ℝ) ≤ 1+(M:ℝ)*(1+Real.log M) := by
  classical
  let f := fun i : ℕ => (Icc 1 (M/i)).image (fun j => triangular i * triangular j)
  have hc : count x ≤ (insert 0 ((Icc 1 M).biUnion f)).card := by
    apply card_le_card
    intro m hm
    obtain ⟨hr, i, j, hrepr⟩ := mem_filter.mp hm
    by_cases hzero : m = 0
    · exact mem_insert.mpr (.inl hzero)
    have hprod : triangular i * triangular j ≤ x := by have := mem_range.mp hr; omega
    have hi : 0 < i := by
      by_contra! hi
      have : i = 0 := by omega
      simp [this,triangular] at hrepr
      omega
    have hj : 0 < j := by
      by_contra! hj
      have : j = 0 := by omega
      simp [this,triangular] at hrepr
      omega
    have sql (a : ℕ) : a^2 ≤ 2*triangular a := by have := twice_tri a; nlinarith
    have pairs : i*j ≤ M := by
      apply (Nat.pow_le_pow_iff_left (n:=2) (by decide)).mp
      calc (i*j)^2 = i^2*j^2 := by ring
           _ ≤ (2*triangular i)*(2*triangular j) := Nat.mul_le_mul (sql i) (sql j)
           _ = 4*(triangular i * triangular j) := by ring
           _ ≤ 4*x := Nat.mul_le_mul_left _ hprod
           _ ≤ M^2 := hs
    apply mem_insert_of_mem
    apply mem_biUnion.mpr
    refine ⟨i,mem_Icc.mpr ⟨hi,(Nat.le_mul_of_pos_right i hj).trans pairs⟩,?_⟩
    exact mem_image.mpr ⟨j, mem_Icc.mpr ⟨hj,(Nat.le_div_iff_mul_le hi).2
      (by simpa [Nat.mul_comm] using pairs)⟩,hrepr⟩
  have hcount : count x ≤ 1 + ∑ i ∈ Icc 1 M, M/i := by
    calc _ ≤ _ := hc
         _ ≤ ((Icc 1 M).biUnion f).card+1 := card_insert_le ..
         _ ≤ (∑ i ∈ Icc 1 M, (f i).card)+1 := Nat.add_le_add_right card_biUnion_le _
         _ ≤ _ := by
           rw [add_comm 1]
           apply Nat.add_le_add_right
           apply sum_le_sum
           intro i _
           exact (card_image_le).trans (by simp)
  have hh := (floor_harmonic M M).2
  have hu := mul_le_mul_of_nonneg_left (harmonic_le_one_add_log M) (Nat.cast_nonneg (α:=ℝ) M)
  exact (by exact_mod_cast hcount : (count x : ℝ) ≤ 1+((∑ i ∈ Icc 1 M, M/i : ℕ):ℝ)).trans
    (by linarith only [hh,hu])

lemma covering_scale (x : ℕ) (hx : 4*256^16 ≤ x) :
    ∃ b : ℕ, 256 ≤ b ∧ 4*b^16 ≤ x ∧ x < 4*(b+1)^16 := by
  let P := fun j : ℕ => 4*j^16 ≤ x
  let b := Nat.findGreatest P x
  have hx' : 256 ≤ x := by omega
  have hb : 256 ≤ b := Nat.le_findGreatest (P:=P) hx' hx
  have small : 4*b^16 ≤ x := Nat.findGreatest_spec (P:=P) hx' hx
  have bigger : b+1 ≤ x := by
    have := Nat.le_self_pow (n:=16) (by decide) b
    omega
  have large := Nat.findGreatest_is_greatest (P:=P) (n:=x) (k:=b+1)
    (show b < b+1 by omega) bigger
  exact ⟨b,hb,small,lt_of_not_ge large⟩


end TriangularProducts

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a085780.main := by
  classical
  refine ⟨1/40000,1025,by norm_num,by norm_num,4*256^16,?_⟩
  intro x hx
  obtain ⟨b,hb,small,large⟩ := TriangularProducts.covering_scale x hx
  have B : (256:ℝ) ≤ b := by exact_mod_cast hb
  have bp : (0:ℝ) < b := by linarith
  have X : 4*(b:ℝ)^16 ≤ x := by exact_mod_cast small
  have Y : (x:ℝ) ≤ 4*((b:ℝ)+1)^16 := by exact_mod_cast large.le
  have b2 : (2:ℝ) ≤ b := by linarith
  have b1 : (1:ℝ) ≤ b := by linarith
  have bp8 : (1:ℝ) ≤ (b:ℝ)^8 := one_le_pow₀ b1
  have xp : 0 < (x:ℝ) := by positivity [X]
  have p8 : (b:ℝ)^8 ≤ Real.sqrt x :=
    (Real.le_sqrt (by positivity) (by positivity)).2 (by nlinarith only [X,sq_nonneg ((b:ℝ)^8)])
  have p8' : Real.sqrt x ≤ 512*(b:ℝ)^8 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    calc
      (x:ℝ) ≤ 4*((b:ℝ)+1)^16 := Y
      _ ≤ 4*(2*(b:ℝ))^16 := by gcongr; linarith
      _ = _ := by ring
  have log4 : (4:ℝ) ≤ Real.log b := by
    have lt := Real.log_le_log (by norm_num : (0:ℝ)< 2^8) (show (2:ℝ)^8 ≤ b by norm_num; linarith)
    rw [Real.log_pow] at lt
    norm_num at lt
    linarith only [Real.log_two_gt_d9,lt]
  have blogx : Real.log b ≤ Real.log x := by
    apply Real.log_le_log bp
    exact_mod_cast (show b ≤ x by have := Nat.le_self_pow (n:=16) (by decide) b; omega)
  have logx : Real.log x ≤ 34*Real.log b := by
    have bb : (b:ℝ)+1 ≤ (b:ℝ)^2 := by nlinarith only [b2,sq_nonneg ((b:ℝ)-2)]
    have big : (x:ℝ) ≤ (b:ℝ)^34 := by
      calc (x:ℝ) ≤ 4*((b:ℝ)+1)^16 := Y
           _ ≤ (b:ℝ)^2*((b:ℝ)^2)^16 := by
             apply mul_le_mul (by nlinarith only [b2,sq_nonneg ((b:ℝ)-2)])
               (pow_le_pow_left₀ (by positivity) bb 16) (by positivity) (by positivity)
           _ = _ := by ring
    simpa [Real.log_pow] using Real.log_le_log xp big
  have logpos : 0 ≤ Real.log (x:ℝ) := by linarith
  constructor
  · have close := TriangularProducts.lower_at b (by omega)
    have mono : (count (4*b^16):ℝ) ≤ count x := by exact_mod_cast TriangularProducts.count_mono small
    have absorb := mul_le_mul_of_nonneg_left log4 (show 0 ≤ (b:ℝ)^8 by positivity)
    have combined := mul_le_mul p8' logx logpos (show 0 ≤ 512*(b:ℝ)^8 by positivity)
    nlinarith only [close,mono,absorb,combined]
  · let M := 4*(b+1)^8
    have hM : 4*x ≤ M^2 := by
      calc _ ≤ 4*(4*(b+1)^16) := Nat.mul_le_mul_left 4 large.le
           _ = _ := by dsimp [M]; ring
    have hu := TriangularProducts.coarse_upper M x hM
    have Mreal : (M:ℝ) = 4*((b:ℝ)+1)^8 := by dsimp [M]; push_cast; ring
    have upperM : (M:ℝ) ≤ 1024*(b:ℝ)^8 := by
      rw [Mreal]
      calc 4*((b:ℝ)+1)^8 ≤ 4*(2*(b:ℝ))^8 := by gcongr; linarith
           _ = _ := by ring
    have Mx : (M:ℝ) ≤ x := by
      have big : (256:ℝ) ≤ (b:ℝ)^8 := B.trans (by exact_mod_cast Nat.le_self_pow (n:=8) (by decide) b)
      have := mul_le_mul_of_nonneg_left big (show 0 ≤ 4*(b:ℝ)^8 by positivity)
      nlinarith only [this,upperM,X]
    have Mpos : (0:ℝ) < M := by rw [Mreal]; positivity
    have hlogM := Real.log_le_log Mpos Mx
    have hsize : (M:ℝ) ≤ 512*Real.sqrt x := by
      have : 2*(b:ℝ)^8 ≤ Real.sqrt x :=
        (Real.le_sqrt (by positivity) (by positivity)).2 (by nlinarith only [X])
      linarith
    have h1 : 1 + Real.log M ≤ 2*Real.log x := by linarith
    have h0 : 0 ≤ 1 + Real.log (M:ℝ) := by
      have : (1:ℝ) ≤ M := by rw [Mreal]; nlinarith [one_le_pow₀ (show 1 ≤ (b:ℝ)+1 by linarith) (n:=8)]
      linarith [Real.log_nonneg this]
    have hmul := mul_le_mul hsize h1 h0 (show 0 ≤ 512*Real.sqrt x by positivity)
    have hone : (1:ℝ) ≤ Real.sqrt x * Real.log x :=
      one_le_mul_of_one_le_of_one_le (bp8.trans p8) (by linarith)
    nlinarith only [hu,hmul,hone]
