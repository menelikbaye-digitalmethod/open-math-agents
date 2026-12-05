import FormalConjectures.GreensOpenProblems.«31»
import Mathlib

/-!
The vector-valued smoothing method of Hou and Zhao (arXiv:2607.01169) yields
a coefficient of 0.9434 on a cofinal sequence of fourth powers. The boundary
certificate uses 13 uniform windows centered in 38 cells. Each packed row
stores successive pairs of equal boundary values in units of 1/10000.
A base-32768 digit stores a value minus 10000, modulo 32768, with the
lowest digit nearest the boundary. The implicit zero digits give the tail.
-/

namespace OMA.Green31Upper

open Finset Filter

private def width (r : ℕ) : ℕ := 12 + 2 * r
private def offset (r : ℕ) : ℕ := 13 - r
private def count (r : ℕ) : ℕ :=
  #[15, 8, 11, 14, 17, 21, 23, 30, 34, 38, 42, 47, 59][r]?.getD 0

private def rows : Array ℕ := #[
  0x7801d002f00400027ff5ffcbff55fe0ffc1ff9dff96002002900a60194034405d808c008dffabfd77f3efd5bf80fea3fc80fe0803c014f841f0ad419e01da0186fee1f5d3dc679aff347dc1ba5ff2b7e1f1be2d4562562442c7b24dbd982d,
  0xe001780260027ffebfed7fb8ff25fe4bfd1ffc4ffe800b003500ab018202e804c80600021ff5bfb6fee4fc8bf64fe6aff120102072817803eb096c14f81538081fd05f247d547a3eef95d6379cd71dee0bc8a14ea41a762f46533c8fd0f25,
  0x3400bc013801a000bffa7fe47fa1ff3dfeb3fe2ffe9002a011403b00a6015e0270038802efff7fe67f8cfe82fbb5f49bf85005d029c08ac174037d07b610880cfff8efb33eea7d83788ceccfd1cf95ff13a39bc6548a5e92451f98354c56c885e,
  0x5c009c00e000cffebff63fd97faaff67ff27ff28008005c015003c0099012c01e00218018ff81fd27f5e7e1dfae3fc4c0188117036408e815182de060c0c34053fea2f95def83cb7773ceaa9ce6390a98b02aa448ac70c0be613681e042a68319,
  0x14005000780087ffdffc9ff0bfdc7fbcff9bff980008020007c0164038008500ec01380167fe0fee9fbc3f2dfdb7fe4a007006e817703960838114823704520827fdb7db4f98be96fc14f62fe8f3cba8ac192501e9031c846386ce09a80b6406efee2,
  0x26003e00480017fedff9fff1bfe47fd2ffce000000c002f008a0154030806a00a000e7ffc7f98fe41fa4fefcff3e002802e809c8193035a06b00d1018102a4043bf62fdb1f69fe47bb8ff554e78a4c308008d1914b01f0c23702a201adfc27e9e7b6f,
  0x8001e00280017ff97fd9ffa5ff4ffedffeafffc005001380370086012802600480078001ffda7f48fd8df8d7fac8017014c04440ac017c02b804ec08400ca00f60053f567c46f42fe05bb21749d225038d05b508c00c740f700677f29fb07ef73d1b788f,
  0xe00140011ffdfff07fdbffbbff93ff87fff002200880170036007400e00170036001dff23fb47ef2fcd7fdd4010009d01f004c40a4013501f402d0034000eff3fff8fea57b14f221dcdfac38fac19aa286c3c40513057c023fedefc38f567e4b7bd37620,
  0x2c0098009fff5ff97ff0ffe4ffd9ffdc0018011003c00a8017002f00540078010000cffa7fdfff8b7e9aff2200b004e00ea0230049008500dc0102009bfe07f4afef5fa13e0d7a0ef061d9e074b0bc312401a6021a01ecff83f6ebd8e79b3f095db7fabaf40a,
  0x440047ffcffd5ff9bff4fff2fffa002000a001d004c00a801400200026004bffd7fd4ff1dfcc7f617faa0072027c0720108021c03b405d006e0001fe3bf877f2dfc73f553d8a792beed8372c58188600bd20e340a97f30fa57ed1bc6af784ec65d3839c7723c,
  0xa001fffe7fecffd5ffb7ffb0001001a005c00f8024004c009000d800c0011ffbffe3ff94fe89fb87fde804601480388080010001b6029002a7ff6fee9fbabf7bfe05fa43f12bd17f8641a7829f83f105690634038ff667cccf5cfe487b6bf59be8bdcc8b8f270a7,
  0x9fff3ff77fecffe3ffe40020010003600880128024004200600040002ffd1ff03fc67f4efdefff3002780aa01c603f407c80d1012e011bff2ff73fdb7fb5bef27d00f855ed87cb28cdd14501e4c28f82cb013ffa27e497ab0f1d1dcf3a8a73ebe583c65f8366f42,
  0xfff5ffbbff77ff3fff80018009001d004800a00130020002c001bfff7fe4ff79fe23fa57f05ffa8015405680e501fa03d80668091007fff77fb57ee2fd93f753e77fc19f69fea4465609fa0ed813f01550078fcd5f1cfd4bf8d0ee43d63b9c2726be2a5c0e378f6e04
]

private def weight (r j : ℕ) : ℕ :=
  if j < 115 then
    if j < offset r then 0 else
      let digit := (rows[r]?.getD 0) / 32768 ^ ((j - offset r)/2) % 32768
      (10000 + digit) % 32768
  else 10000

private def addUp (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => addUp f n + f n

private lemma addUp_eq (f : ℕ → ℕ) (n : ℕ) :
    addUp f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [addUp]
  | succ n ih => rw [addUp, sum_range_succ, ih]

private lemma addUp_fin (f : ℕ → ℕ) (n : ℕ) : addUp f n = ∑ i : Fin n, f i :=
  (addUp_eq f n).trans (Fin.sum_univ_eq_sum_range f n).symm

private def coverTerm (q r : ℕ) : ℕ :=
  count r * addUp (fun i => weight r (q + offset r + i)) (width r)

private def coverNum (q : ℕ) : ℕ := addUp (coverTerm q) 13

private lemma coverNum_eq (q : ℕ) :
    coverNum q = ∑ r : Fin 13, count r * ∑ i ∈ range (width r), weight r (q + offset r + i) := by
  rw [coverNum, addUp_fin]
  simp only [coverTerm, addUp_eq]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private lemma cover_check :
    (List.range 115).all (fun q => decide (100120000 ≤ coverNum q)) = true := by
  decide +kernel

private lemma cover_cert (q : Fin 115) : 100120000 ≤ coverNum q :=
  of_decide_eq_true (List.all_eq_true.mp cover_check q.val (List.mem_range.mpr q.isLt))

-- The second moment certifies the boundary contribution b ≤ 24.819.
private def moment (r : ℕ) : ℕ :=
  count r * width r * addUp (fun j => weight r j ^ 2) 115

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private lemma norm_check : 2 * addUp moment 13 ≤ 217079182800000 := by
  decide +kernel

private lemma norm_cert :
    2 * (∑ r : Fin 13, count r * width r * ∑ j ∈ range 115, weight r j ^ 2)
      ≤ 217079182800000 := by
  simpa only [addUp_fin moment 13, moment, addUp_eq] using norm_check

private lemma total_width : ∑ r : Fin 13, count r * width r = 10012 := by decide
private lemma total_count : ∑ r : Fin 13, count r = 359 := by decide

noncomputable section

private def W (r : Fin 13) (j : ℕ) : ℝ := (weight r j : ℝ) / 10000
private def Q (r : Fin 13) (h J j : ℕ) : ℝ := W r (j/h) + W r ((J-1-j)/h) - 1
private def window (r : Fin 13) (q : ℕ) : ℝ :=
  ∑ i ∈ range (width r), W r (q + offset r + i)

private lemma centered (r : Fin 13) : 2 * offset r + width r = 38 := by
  have := r.isLt
  unfold offset width
  omega

private lemma mix_sum : ∑ r : Fin 13, (count r : ℝ) * width r = 10012 := by
  exact_mod_cast total_width

private lemma count_sum : ∑ r : Fin 13, (count r : ℝ) = 359 := by
  exact_mod_cast total_count

private lemma tail_weight (r : Fin 13) {j : ℕ} (hj : 115 ≤ j) : weight r j = 10000 := by
  simp [weight, not_lt.mpr hj]

private lemma tail_W (r : Fin 13) {j : ℕ} (hj : 115 ≤ j) : W r j = 1 := by
  norm_num [W, tail_weight r hj]

private lemma cover (q : ℕ) : 10012 ≤ ∑ r : Fin 13, (count r : ℝ) * window r q := by
  have h : 100120000 ≤ coverNum q := by
    by_cases hq : q < 115
    · exact cover_cert ⟨q, hq⟩
    · have ht (r : Fin 13) (i : ℕ) : weight r (q + offset r + i) = 10000 :=
        tail_weight r (by omega)
      have hs (r : Fin 13) : count r * (∑ i ∈ range (width r), weight r (q + offset r + i)) =
          (count r * width r) * 10000 := by simp [ht, mul_assoc]
      simp only [coverNum_eq, hs, ← sum_mul, total_width]; decide
  have h' : (100120000 : ℝ) ≤ (coverNum q : ℝ) := by exact_mod_cast h
  simp only [coverNum_eq, Nat.cast_sum, Nat.cast_mul] at h'
  simp only [window, W, ← sum_div, ← mul_div_assoc]
  exact (le_div_iff₀ (by norm_num)).2 (by norm_num; exact h')

-- A translated block of length h sees two adjacent cells in proportions h-b and b.
private lemma cell (f : ℕ → ℝ) {h x : ℕ} (hh : 0 < h) :
    (∑ j ∈ range h, f ((x+j)/h)) =
      ((h : ℝ) - ↑(x%h)) * f (x/h) + ↑(x%h) * f (x/h+1) := by
  have hb := Nat.mod_lt x hh
  have hd (j : ℕ) : (x+j)/h = x/h + (x%h+j)/h := by
    have hx := Nat.div_add_mod x h
    conv_lhs => rw [show x+j = h*(x/h)+(x%h+j) by omega, Nat.mul_add_div hh]
  have hsum := sum_range_add (fun j => f ((x+j)/h)) (h-x%h) (x%h)
  rw [Nat.sub_add_cancel hb.le] at hsum
  have h₀ (j : ℕ) (hj : j ∈ range (h-x%h)) : f ((x+j)/h) = f (x/h) := by
    rw [mem_range] at hj
    rw [hd, Nat.div_eq_of_lt (show x%h+j < h by omega), add_zero]
  have h₁ (j : ℕ) (hj : j ∈ range (x%h)) : f ((x+(h-x%h+j))/h) = f (x/h+1) := by
    rw [mem_range] at hj
    have hz : (x%h+(h-x%h+j))/h = 1 :=
      Nat.div_eq_of_lt_le (by omega) (by omega)
    rw [hd, hz]
  rw [hsum, sum_congr rfl h₀, sum_congr rfl h₁]
  simp [nsmul_eq_mul, Nat.cast_sub hb.le]

private lemma grid (f : ℕ → ℝ) {h : ℕ} (hh : 0 < h) (x m : ℕ) :
    (∑ j ∈ range (m*h), f ((x+j)/h)) =
      ((h : ℝ)-↑(x%h)) * (∑ i ∈ range m, f (x/h+i)) +
        ↑(x%h) * ∑ i ∈ range m, f (x/h+i+1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ, sum_range_succ]
    simp only [← Nat.add_assoc, cell f hh, Nat.add_mul_div_right _ _ hh,
      Nat.add_mul_mod_self_right]
    ring

private lemma left_cover {h : ℕ} (hh : 0 < h) (x : ℕ) :
    10012 * (h : ℝ) ≤
      ∑ r : Fin 13, (count r : ℝ) * ∑ s ∈ range (width r*h), W r ((x+offset r*h+s)/h) := by
  have hs (r : Fin 13) :
      (∑ s ∈ range (width r*h), W r ((x+offset r*h+s)/h)) =
        ((h : ℝ)-↑(x%h)) * window r (x/h) + ↑(x%h) * window r (x/h+1) := by
    rw [grid (W r) hh (x+offset r*h)]
    simp [window, Nat.add_mul_div_right _ _ hh, add_assoc, add_left_comm, add_comm]
  simp_rw [hs, mul_add, mul_left_comm (count _ : ℝ), sum_add_distrib, ← mul_sum]
  have hb : (↑(x%h) : ℝ) ≤ h := by exact_mod_cast (Nat.mod_lt x hh).le
  nlinarith only [mul_le_mul_of_nonneg_left (cover (x/h)) (sub_nonneg.mpr hb),
    mul_le_mul_of_nonneg_left (cover (x/h+1)) (Nat.cast_nonneg (x%h) : 0 ≤ (↑(x%h) : ℝ))]

private lemma cover_Q {h N x : ℕ} (hh : 0 < h) (hx : x ≤ N) :
    10012 * (h : ℝ) ≤ ∑ r : Fin 13, (count r : ℝ) * ∑ s ∈ range (width r*h),
      Q r h (N+38*h) (x+offset r*h+s) := by
  have hr (r : Fin 13) :
      (∑ s ∈ range (width r*h), W r ((N+38*h-1-(x+offset r*h+s))/h)) =
        ∑ s ∈ range (width r*h), W r ((N-x+offset r*h+s)/h) := by
    rw [← sum_range_reflect (fun s => W r ((N-x+offset r*h+s)/h)) (width r*h)]
    refine sum_congr rfl fun s hs => ?_
    rw [mem_range] at hs
    have hc := congrArg (· * h) (centered r)
    simp only [Nat.add_mul, Nat.mul_assoc] at hc
    congr 2
    omega
  simp only [Q, sum_sub_distrib, sum_add_distrib, hr, sum_const, card_range, nsmul_eq_mul,
    mul_one, mul_sub, mul_add, Nat.cast_mul, ← mul_assoc, ← sum_mul, mix_sum]
  linarith only [left_cover hh x, left_cover hh (N-x)]

private lemma norm_Q {h J : ℕ} (hh : 0 < h) (hJ : 2 * (115*h) ≤ J) (r : Fin 13) :
    (∑ j ∈ range J, Q r h J j ^ 2) =
      (J : ℝ) + 2*(h : ℝ)*((∑ i ∈ range 115, W r i ^ 2) - 115) := by
  have ht {j : ℕ} (hj : 115*h ≤ j) : W r (j/h) = 1 :=
    tail_W r ((Nat.le_div_iff_mul_le hh).2 (by simpa [mul_comm] using hj))
  have hpt (j : ℕ) (hj : j ∈ range J) :
      Q r h J j ^ 2 = 1 + (W r (j/h)^2-1) + (W r ((J-1-j)/h)^2-1) := by
    rw [mem_range] at hj
    unfold Q
    by_cases hleft : 115*h ≤ j
    · rw [ht hleft]; ring
    · rw [ht (show 115*h ≤ J-1-j by omega)]; ring
  have hs : (∑ j ∈ range J, (W r (j/h)^2-1)) =
      (h : ℝ) * ∑ i ∈ range 115, (W r i ^ 2-1) := by
    have htail : (∑ j ∈ Ico (115*h) J, (W r (j/h)^2-1)) = 0 :=
      sum_eq_zero fun j hj => by rw [ht (mem_Ico.mp hj).1]; norm_num
    rw [← sum_range_add_sum_Ico _ (show 115*h ≤ J by omega), htail, add_zero]
    simpa only [Nat.zero_div, Nat.zero_mod, Nat.cast_zero, sub_zero, zero_add, zero_mul,
      add_zero] using grid (fun i => W r i ^ 2-1) hh 0 115
  rw [sum_congr rfl hpt, sum_add_distrib, sum_add_distrib,
    sum_range_reflect (fun j => W r (j/h)^2-1), hs]
  simp only [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_one, Nat.cast_ofNat]
  ring

private lemma mixed_norm {h N : ℕ} (hh : 0 < h) (hN : 230*h ≤ N) :
    (∑ r : Fin 13, (count r : ℝ) * width r * ∑ j ∈ range (N+38*h), Q r h (N+38*h) j ^ 2) ≤
      10012*((N : ℝ)+(24819/1000)*(h : ℝ)) := by
  have hnum : (2 : ℝ) *
      (∑ r : Fin 13, (count r : ℝ) * width r * ∑ i ∈ range 115, (weight r i : ℝ)^2)
        ≤ 217079182800000 := by exact_mod_cast norm_cert
  have hn : 2 * (∑ r : Fin 13, (count r : ℝ) * width r * ∑ i ∈ range 115, W r i ^ 2) ≤
      10012*((24819/1000 : ℝ)+192) := by
    simp only [W, div_pow, ← sum_div, ← mul_div_assoc]
    apply (div_le_iff₀ (by positivity)).2
    norm_num
    exact hnum
  simp_rw [norm_Q hh (show 2*(115*h) ≤ N+38*h by omega), mul_add, mul_sub,
    sum_add_distrib, sum_sub_distrib, mul_left_comm ((count _ : ℝ) * ↑(width _)),
    ← sum_mul, ← mul_sum, mix_sum, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  rw [← sum_mul, mix_sum]
  nlinarith only [mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg h : 0 ≤ (h : ℝ))]

private def place (o : ℕ) (p : ℕ × ℕ) : ℕ := p.1 + o + p.2
private def freq (A : Finset ℕ) (o l j : ℕ) : ℕ :=
  ((A ×ˢ range l).filter fun p => place o p = j).card

private lemma fold_freq {A : Finset ℕ} {o l J : ℕ}
    (hm : ∀ p ∈ A ×ˢ range l, place o p ∈ range J) (g : ℕ → ℝ) :
    (∑ j ∈ range J, g j * freq A o l j) = ∑ x ∈ A, ∑ s ∈ range l, g (x+o+s) := by
  rw [← sum_product']
  simpa [freq, nsmul_eq_mul, mul_comm, place] using
    sum_fiberwise_of_maps_to' hm g

-- The square of each fiber size counts ordered collisions. Off the diagonal
-- the two shifts determine both endpoints by the Sidon property.
private lemma energy {A : Finset ℕ} (hA : IsSidon (A : Set ℕ)) {o l J : ℕ}
    (hm : ∀ p ∈ A ×ˢ range l, place o p ∈ range J) :
    (∑ j ∈ range J, freq A o l j ^ 2) ≤ l ^ 2 + A.card*l := by
  let B := A ×ˢ range l
  let D := (B ×ˢ B).filter fun p => place o p.1 = place o p.2
  have htotal : (∑ j ∈ range J, freq A o l j ^ 2) = D.card := by
    rw [card_eq_sum_card_fiberwise (s := D) (t := range J) (f := fun p : (ℕ × ℕ) × (ℕ × ℕ) => place o p.1)
      (fun p hp => hm _ (mem_product.mp (mem_filter.mp hp).1).1)]
    refine sum_congr rfl fun j _ => ?_
    have he : D.filter (fun p => place o p.1 = j) =
        (B.filter fun p => place o p = j) ×ˢ (B.filter fun p => place o p = j) := by
      ext p
      simp only [D, mem_filter, mem_product]
      grind
    rw [he, card_product, pow_two]
    rfl
  have hd : (D.filter fun p => p.1 = p.2) = B.diag := by
    ext p
    simp only [D, mem_filter, mem_product, mem_diag]
    grind
  have hoff : (D.filter fun p => p.1 ≠ p.2).card ≤ (range l ×ˢ range l).card := by
    apply card_le_card_of_injOn (fun p => (p.1.2, p.2.2))
    · intro p hp
      simp only [mem_coe, D, B, mem_filter, mem_product] at hp ⊢
      exact ⟨hp.1.1.1.2, hp.1.1.2.2⟩
    · rintro ⟨⟨a,s⟩,⟨b,t⟩⟩ hp ⟨⟨c,u⟩,⟨d,v⟩⟩ hq he
      have ⟨h₁,h₂⟩ := Prod.ext_iff.mp he
      dsimp at h₁ h₂
      subst u
      subst v
      obtain ⟨hp, hne⟩ := mem_filter.mp hp
      obtain ⟨hq, _⟩ := mem_filter.mp hq
      obtain ⟨hab, hp'⟩ := mem_filter.mp hp
      obtain ⟨hcd, hq'⟩ := mem_filter.mp hq
      obtain ⟨ha, hb⟩ := mem_product.mp hab
      obtain ⟨hc, hd⟩ := mem_product.mp hcd
      dsimp [place] at hp' hq'
      have e : a+d = c+b := by omega
      rcases hA a (mem_product.mp ha).1 c (mem_product.mp hc).1 d
        (mem_product.mp hd).1 b (mem_product.mp hb).1 e with ⟨rfl,rfl⟩ | ⟨rfl,_⟩
      · rfl
      · exact (hne (Prod.ext rfl (show s = t by omega))).elim
  rw [htotal, ← card_filter_add_card_filter_not (s := D) (p := fun p => p.1 = p.2), hd,
    diag_card]
  simpa [B, pow_two, add_comm] using Nat.add_le_add_left hoff B.card

private lemma quadratic {N h : ℕ} (hh : 0 < h) (hN : 230*h ≤ N)
    (A : Finset ℕ) (hA : IsSidon (A : Set ℕ)) (hsub : ∀ x ∈ A, x ≤ N) :
    (A.card : ℝ)^2 ≤ ((N : ℝ)+(24819/1000)*(h : ℝ)) *
      (1 + (359/10012 : ℝ)*(A.card : ℝ)/(h : ℝ)) := by
  let J := N+38*h
  let u (r : Fin 13) (j : ℕ) : ℝ := freq A (offset r*h) (width r*h) j
  let e (r : Fin 13) : ℝ := (count r : ℝ) / width r
  let w (r : Fin 13) : ℝ := (count r : ℝ) * width r
  have hw (r : Fin 13) : 0 < (width r : ℝ) := by simp [width]; positivity
  have he (r : Fin 13) : 0 ≤ e r := div_nonneg (Nat.cast_nonneg _) (hw r).le
  have hw' (r : Fin 13) : 0 ≤ w r := by dsimp [w]; positivity
  have hm (r : Fin 13) (p : ℕ × ℕ) (hp : p ∈ A ×ˢ range (width r*h)) :
      place (offset r*h) p ∈ range J := by
    have hc := congrArg (· * h) (centered r)
    simp only [Nat.add_mul, Nat.mul_assoc] at hc
    obtain ⟨ha, hs⟩ := mem_product.mp hp
    have := hsub _ ha
    rw [mem_range] at hs ⊢
    unfold place J
    omega
  have hc : (10012 : ℝ)*h*A.card ≤
      ∑ r : Fin 13, ∑ j ∈ range J, (count r : ℝ)*Q r h J j*u r j := by
    simp_rw [mul_assoc, ← mul_sum, u, fold_freq (hm _), mul_sum]
    rw [sum_comm]
    simpa [J, ← mul_sum, nsmul_eq_mul, mul_comm, mul_left_comm, mul_assoc] using
      (sum_le_sum fun x hx => cover_Q hh (hsub x hx) :
        (∑ x ∈ A, (10012 : ℝ)*h) ≤ _)
  have hu (r : Fin 13) : (∑ j ∈ range J, u r j ^ 2) ≤
      ((width r : ℝ)*h)^2 + A.card*((width r : ℝ)*h) := by
    dsimp [u]
    exact_mod_cast energy hA (hm r)
  have he' : (∑ r : Fin 13, e r * ∑ j ∈ range J, u r j ^ 2) ≤
      (10012 : ℝ)*h^2+359*A.card*h := by
    calc
      _ ≤ ∑ r : Fin 13, e r * (((width r : ℝ)*h)^2+A.card*((width r : ℝ)*h)) :=
        sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (hu r) (he r)
      _ = _ := by
        have h (r : Fin 13) : e r * (((width r : ℝ)*h)^2+A.card*((width r : ℝ)*h)) =
            w r * (h : ℝ)^2 + (count r : ℝ)*(A.card*h) := by
          dsimp [e, w]
          field_simp [(hw r).ne']
        simp_rw [h, sum_add_distrib, ← sum_mul, w, mix_sum, count_sum]
        ring
  -- The two Cauchy–Schwarz weights have product (count r)².
  let S := (univ : Finset (Fin 13)) ×ˢ range J
  have hcs := sum_sq_le_sum_mul_sum_of_sq_le_mul S
    (r := fun p => (count p.1 : ℝ)*Q p.1 h J p.2*u p.1 p.2)
    (f := fun p => w p.1*Q p.1 h J p.2^2) (g := fun p => e p.1*u p.1 p.2^2)
    (fun p _ => mul_nonneg (hw' p.1) (sq_nonneg _))
    (fun p _ => mul_nonneg (he p.1) (sq_nonneg _)) (fun p _ => by
      apply le_of_eq
      dsimp [w, e]
      field_simp [(hw p.1).ne'])
  simp only [S, sum_product, ← mul_sum] at hcs
  have hnorm := mixed_norm hh hN
  have hpos : 0 ≤ (10012 : ℝ)*h*A.card := by positivity
  have hh' : 0 < (h : ℝ) := by exact_mod_cast hh
  have hproduct := (pow_le_pow_left₀ hpos hc 2).trans
    (hcs.trans (mul_le_mul hnorm he'
      (sum_nonneg fun r _ => mul_nonneg (he r) (sum_nonneg fun _ _ => sq_nonneg _))
      (by positivity)))
  apply le_of_mul_le_mul_left ?_ (show 0 < (10012*(h : ℝ))^2 by positivity)
  convert hproduct using 1 <;> field_simp [hh'.ne']

private lemma closing {t k : ℝ} (ht : 1000000 ≤ t)
    (h : k^2 ≤ (t^4+(24819/1000)*(38/1000*t^3)) *
      (1 + (359/10012)*k/(38/1000*t^3))) :
    k ≤ t^2 + (9434/10000)*t := by
  let α : ℝ := 44875/47557
  let β : ℝ := 471561/500000
  let m := t^2 + (9434/10000 : ℝ)*t
  have ht₀ : 0 < t := by linarith
  have h' : k^2 ≤ t^4 + β*t^3 + α*(t+β)*k := by
    convert h using 1
    dsimp [α, β]
    field_simp [ht₀.ne']
    ring
  have ht₂ : t ≤ t^2 := by nlinarith only [mul_nonneg ht₀.le (show 0 ≤ t-1 by linarith)]
  have hp : 1000000*t^2 ≤ t^3 := by
    nlinarith only [mul_le_mul_of_nonneg_right ht (sq_nonneg t)]
  have hm : t^4 + β*t^3 + α*(t+β)*m ≤ m^2 := by
    dsimp [α, β, m]
    nlinarith only [ht₀, ht₂, hp]
  change k ≤ m
  by_contra! hk
  have hs : 0 < (k-m)*(k+m-α*(t+β)) :=
    mul_pos (sub_pos.mpr hk) (by dsimp [m, α, β] at hk ⊢; linarith only [ht, ht₂, hk])
  nlinarith only [h', hm, hs]

private lemma fourth_power (n : ℕ) (hn : 100000 ≤ n) :
    Green31.F ((10*n)^4) ≤
      Real.sqrt (((10*n)^4 : ℕ) : ℝ) + (9434/10000 : ℝ)*(((10*n)^4 : ℕ) : ℝ)^(4⁻¹ : ℝ) := by
  let N := (10*n)^4
  let h := 38*n^3
  let t : ℝ := (10*n : ℕ)
  have ht : 1000000 ≤ t := by dsimp [t]; exact_mod_cast (show 1000000 ≤ 10*n by omega)
  have ht₀ : 0 ≤ t := by linarith
  have hh : 0 < h := by dsimp [h]; positivity
  have hN : 230*h ≤ N := by
    calc
      _ = 8740*n^3 := by dsimp [h]; ring
      _ ≤ (10000*n)*n^3 := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by dsimp [N]; ring
  have htN : (N : ℝ) = t^4 := by simp [N, t]
  have hth : (h : ℝ) = (38/1000 : ℝ)*t^3 := by dsimp [h, t]; push_cast; ring
  have hsqrt : Real.sqrt (t^4) = t^2 := by
    rw [show t^4 = (t^2)^2 by ring, Real.sqrt_sq (sq_nonneg t)]
  have hroot : (t^4)^(4⁻¹ : ℝ) = t := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht₀]
    norm_num
  change Green31.F N ≤ _
  rw [show (((10*n)^4 : ℕ) : ℝ) = t^4 from htN, hsqrt, hroot]
  unfold Green31.F Finset.maxSidonSubsetCard
  set M : ℝ := t^2+(9434/10000 : ℝ)*t
  refine (Nat.cast_le.mpr (Finset.sup_le (fun A hA => Nat.le_floor ?_))).trans
    (Nat.floor_le (by dsimp [M]; positivity))
  rw [mem_filter, mem_powerset] at hA
  have hq := quadratic hh hN A hA.2 fun x hx => (mem_Icc.mp (hA.1 hx)).2
  rw [htN, hth] at hq
  exact closing ht hq

lemma frequent_bound : ∃ᶠ N in atTop,
    Green31.F N ≤ Real.sqrt (N : ℝ)+(9434/10000 : ℝ)*(N : ℝ)^(4⁻¹ : ℝ) := by
  refine frequently_atTop.mpr fun b => ?_
  let n := b+100000
  have hbn : b ≤ 10*n := by dsimp [n]; omega
  refine ⟨(10*n)^4, hbn.trans ?_, fourth_power n (by dsimp [n]; omega)⟩
  simpa using (Nat.pow_le_pow_right (n := 10*n) (by dsimp [n]; omega) (by decide : 1 ≤ 4))

end
end OMA.Green31Upper

noncomputable def OMA.answer (N : ℕ) : ℝ :=
  Real.sqrt (N : ℝ) + (9434/10000 : ℝ)*(N : ℝ)^(4⁻¹ : ℝ)

theorem OMA.solution :
    Green31.green_31.upper.answer = OMA.answer → type_of% @Green31.green_31.upper := by
  intro h
  rw [h]
  refine ⟨OMA.Green31Upper.frequent_bound, 9434/10000, by norm_num, 0,
    Filter.Eventually.of_forall fun n => ?_⟩
  unfold OMA.answer
  linarith
