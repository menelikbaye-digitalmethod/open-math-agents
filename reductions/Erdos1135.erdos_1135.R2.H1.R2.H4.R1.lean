import OMAReductions.R_Erdos1135_erdos_1135_R2_H1_R2

/-!
The first k accelerated steps have a fixed parity pattern modulo 2^k.
The certificate checks a sufficient integer inequality at 2048, which
implies the sixth-power inequality for every larger start in the class.
Of the 4864 classes modulo 65536 in the parent domain, 2750 have a
certificate with at most 16 steps. The remaining classes are split by
their first three parity bits.
-/

namespace OMA.R_Erdos1135_erdos_1135_R2_H1_R2_H4_R1

open Finset Function

private def T (n : ℕ) : ℕ := if n % 2 = 0 then n/2 else (3*n+1)/2

private def odds (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => n%2 + odds (T n) k

private theorem odds_card (k n : ℕ) :
    odds n k = ((range k).filter fun i => T^[i] n % 2 = 1).card := by
  induction k generalizing n with
  | zero => simp [odds]
  | succ k ih =>
    rw [odds, ih]
    simp only [card_filter]
    rw [sum_range_succ']
    have he : (if n % 2 = 1 then 1 else 0) = n % 2 := by split <;> omega
    have ht : (∑ i ∈ range k, if T^[i+1] n % 2 = 1 then 1 else 0) =
        (∑ i ∈ range k, if T^[i] (T n) % 2 = 1 then 1 else 0) := by
      apply sum_congr rfl
      intro i _
      by_cases hi : T^[i] (T n) % 2 = 1
      · have hj : T^[i+1] n % 2 = 1 := by rw [Function.iterate_succ_apply]; exact hi
        simp only [if_pos hi, if_pos hj]
      · have hj : ¬ T^[i+1] n % 2 = 1 := by rw [Function.iterate_succ_apply]; exact hi
        simp only [if_neg hi, if_neg hj]
    rw [ht]
    change _ = _ + (if n%2=1 then 1 else 0)
    rw [he, Nat.add_comm]

private theorem odds_shift (k x r : ℕ) : odds (2^k*x+r) k = odds r k := by
  have step (w b : ℕ) : T (2*w+b) = (if b%2 = 0 then 1 else 3)*w + T b := by
    unfold T
    split_ifs <;> omega
  induction k generalizing x r with
  | zero => rfl
  | succ k ih =>
    rw [show 2^(k+1)*x+r = 2*(2^k*x)+r by ring, odds, odds, step]
    let m : ℕ := if r%2=0 then 1 else 3
    change (2*(2^k*x)+r)%2 + odds (m*(2^k*x)+T r) k = r%2 + odds (T r) k
    rw [show m*(2^k*x) = 2^k*(m*x) by ring, ih]
    omega

private def test (r k : ℕ) : Prop :=
  let s := odds r k
  (2046+2*s)*3^s < 2046*2^k

private instance (r k : ℕ) : Decidable (test r k) := by unfold test; infer_instance

private theorem test_sixth {r k : ℕ} (h : test r k) :
    let s := odds r k
    (2046+2*s)*(3^s)^6 < 2046*(2^k)^6 := by
  let s := odds r k
  let A : ℕ := 3^s
  let B : ℕ := 2^k
  change (2046+2*s)*A < 2046*B at h
  change (2046+2*s)*A^6 < 2046*B^6
  have hle : A ≤ B := by
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2046)
    exact (Nat.mul_le_mul_right _ (Nat.le_add_right 2046 (2*s))).trans h.le
  have ha : 0 < A := by dsimp [A]; positivity
  rw [show A^6 = A*A^5 by ring, show B^6 = B*B^5 by ring]
  rw [← mul_assoc, ← mul_assoc]
  exact (Nat.mul_lt_mul_of_pos_right h (pow_pos ha _)).trans_le
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hle _))

private theorem transfer {s k n : ℕ} (hn : 2048 < n)
    (h : (2046+2*s)*(3^s)^6 < 2046*(2^k)^6) :
    (n-2+2*s)*(3^s)^6 < (n-2)*(2^k)^6 := by
  have h₀ : n-2 = 2046+(n-2048) := by omega
  have h₁ : (3^s : ℕ)^6 ≤ (2^k)^6 := by
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2046)
    exact (Nat.mul_le_mul_right _ (Nat.le_add_right 2046 (2*s))).trans h.le
  calc
    (n-2+2*s)*(3^s)^6 = (2046+2*s)*(3^s)^6 + (n-2048)*(3^s)^6 := by rw [h₀]; ring
    _ < 2046*(2^k)^6 + (n-2048)*(2^k)^6 :=
      Nat.add_lt_add_of_lt_of_le h (Nat.mul_le_mul_left _ h₁)
    _ = (n-2)*(2^k)^6 := by rw [h₀]; ring

private theorem witnessed {b n k : ℕ} (hn : 2048 < n) (hk : k ≤ b)
    (h : test (n % 2^b) k) :
    ∃ k : ℕ, let s := ((range k).filter fun i => T^[i] n % 2 = 1).card
      (n-2+2*s)*(3^s)^6 < (n-2)*(2^k)^6 := by
  have heq : n = 2^k * (2^(b-k)*(n/2^b)) + n%2^b := by
    rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hk, Nat.div_add_mod]
  have ho : odds n k = odds (n % 2^b) k := by
    conv_lhs => rw [heq]
    exact odds_shift _ _ _
  refine ⟨k,?_⟩
  dsimp only
  rw [← odds_card, ho]
  exact transfer hn (test_sixth h)

private def requires (r : ℕ) : Prop :=
  r%4 = 3 ∧ r%16 ≠ 3 ∧ r%32 ≠ 11 ∧ r%32 ≠ 23 ∧
    r ∉ ([7,15,39,59,79,95,123,135,143,175,187,199,219] : List ℕ)

private instance (r : ℕ) : Decidable (requires r) := by unfold requires; infer_instance

private def coarse : List ℕ := [27, 31, 47, 63, 71, 91, 103, 111, 127, 155, 159, 167, 191, 207, 223, 231, 239, 251, 255]

private theorem coarse_complete (r : ℕ) (hr : r < 256) (hc : requires r) : r ∈ coarse := by
  have closed : (List.range 256).all (fun n => !decide (requires n) || decide (n ∈ coarse)) = true := by
    decide +kernel
  have h := List.all_eq_true.mp closed r (List.mem_range.mpr hr)
  simpa [hc] using h

-- Each base-32 digit is a witness length, or zero for a remaining lift.
private def row : ℕ → ℕ
  | 27 => 0xf0300f000007c20004000031ad0340003400001f0031e0000008000f04200031ad0340003400000100320003c0083df000000031ad03400036000000003200042000001083c00031ad03400034000400f0300f040007800000010031ad0340083400001e0031f0000000000f00000031ad0340003410002000301003c1003de000000831ad03400034000020003000000000420003c00031ad0340003400
  | 31 => 0x6814083150601408014f001400314d635406b550681400315063d5003d40001400314d635406b5406814003140601407c1407bd400314d635406b5406814f0314f6014004140841407b14d635406b5406815003140601400014f841408314d635406b540681500314063d4003d50001408314d635406b540681400314064140781507bd400314d635406b5406c14f0314f6414080140001507b14d635406b540
  | 47 => 0x5000c5418f5400f500005000c5358d501ad501a05000c50180501f0501ef5000c5358d501ad501a053c0c53d805001050210501ec5358d501ad501a05400c501805000053e105020c5358d501ad501a05400c5018f5000f540005020c5358d501ad501a05000c50190501e0541ef5000c5358d501ad501b053c0c53d905020050000541ec5358d501ad501a05020c541805020053c005000c5358d501ad541a0
  | 63 => 0x7aa0002810629ac6a80d6a80d028006280c8280f02a0f7a800629ac6a80d6a80d829e0629ec828100280002a0f629ac6a80d6a80d0281062a0c02810029e002800629ac6a80d6aa0d0280062a0c7aa007a80002800629ac6a80d6a80d028006280c0280f8280f7a800629ac6a80d6a80d029e0629ec02800828108280f629ac6a80d6a80d02a006280c02800029f082810629ac6a80d6a80d02a006280c7a800
  | 71 => 0x629ac6a80d6a80d829e0629ec828100280002a0f629ac6a80d6a80d0281062a0c02810029e002800629ac6a80d6aa0d0280062a0c7aa007a80002800629ac6a80d6a80d028006280c0280f8280f7a800629ac6a80d6a80d029e0629ec02800828108280f629ac6a80d6a80d02a006280c02800029f082810629ac6a80d6a80d02a006280c7a8007aa0002810629ac6a80d6a80d028006280c8280f02a0f7a800
  | 91 => 0x7b14d635406b5406815003140601400014f841408314d635406b540681500314063d4003d50001408314d635406b540681400314064140781507bd400314d635406b5406c14f0314f6414080140001507b14d635406b5406814083150601408014f001400314d635406b550681400315063d5003d40001400314d635406b5406814003140601407c1407bd400314d635406b5406814f0314f601400414084140
  | 103 => 0x42000001083c00031ad03400034000400f0300f040007800000010031ad0340083400001e0031f0000000000f00000031ad0340003410002000301003c1003de000000831ad03400034000020003000000000420003c00031ad03400034000000f0300f000007c20004000031ad0340003400001f0031e0000008000f04200031ad0340003400000100320003c0083df000000031ad03400036000000003200
  | 111 => 0x6b5406815003140601400014f841408314d635406b540681500314063d4003d50001408314d635406b540681400314064140781507bd400314d635406b5406c14f0314f6414080140001507b14d635406b5406814083150601408014f001400314d635406b550681400315063d5003d40001400314d635406b5406814003140601407c1407bd400314d635406b5406814f0314f6014004140841407b14d63540
  | 127 => 0x8000000000780000018d681a0001a08001000180801e0801ef000000418d681a0001a000010001800000000210001e00018d681a0001a000000781807800003e10002000018d681a0001a00000f8018f0000004000782100018d681a0001a00000080190001e0041ef800000018d681a0001b000000001900021000000841e00018d681a0001a000200781807820003c00000008018d681a0041a00000f0018f
  | 155 => 0x541ef5000c5358d501ad501b053c0c53d905020050000541ec5358d501ad501a05020c541805020053c005000c5358d501ad541a05000c5418f5400f500005000c5358d501ad501a05000c50180501f0501ef5000c5358d501ad501a053c0c53d805001050210501ec5358d501ad501a05400c501805000053e105020c5358d501ad501a05400c5018f5000f540005020c5358d501ad501a05000c50190501e0
  | 159 => 0x84000635a068000680000020064000780107be0000000635a0680006c0000000064000840000021078000635a06800068000801e0601e08000f0000000200635a0680106800003c0063e0000000001e000000635a068000682000400060200782007bc0000010635a068000680000400060000000008400078000635a06800068000001e0601e00000f8400080000635a0680006800003e0063c0000010001e0
  | 167 => 0x6b5406c14f0314f6414080140001507b14d635406b5406814083150601408014f001400314d635406b550681400315063d5003d40001400314d635406b5406814003140601407c1407bd400314d635406b5406814f0314f6014004140841407b14d635406b5406815003140601400014f841408314d635406b540681500314063d4003d50001408314d635406b540681400314064140781507bd400314d63540
  | 191 => 0x8000c00000000108000f0000c6b40d0000d0000003c0c03c00001f0800100000c6b40d0000d000007c00c780000020003c108000c6b40d0000d000000400c8000f0020f7c0000000c6b40d0000d800000000c80010800000420f0000c6b40d0000d0001003c0c03c10001e0000000400c6b40d0020d000007800c7c0000000003c000000c6b40d0000d040008000c0400f0400f780000020c6b40d0000d
  | 207 => 0x501ad541a05000c5418f5400f500005000c5358d501ad501a05000c50180501f0501ef5000c5358d501ad501a053c0c53d805001050210501ec5358d501ad501a05400c501805000053e105020c5358d501ad501a05400c5018f5000f540005020c5358d501ad501a05000c50190501e0541ef5000c5358d501ad501b053c0c53d905020050000541ec5358d501ad501a05020c541805020053c005000c5358d
  | 223 => 0x6280c7a8007aa0002810629ac6a80d6a80d028006280c8280f02a0f7a800629ac6a80d6a80d829e0629ec828100280002a0f629ac6a80d6a80d0281062a0c02810029e002800629ac6a80d6aa0d0280062a0c7aa007a80002800629ac6a80d6a80d028006280c0280f8280f7a800629ac6a80d6a80d029e0629ec02800828108280f629ac6a80d6a80d02a006280c02800029f082810629ac6a80d6a80d02a00
  | 231 => 0x5358d501ad501a05000c50180501f0501ef5000c5358d501ad501a053c0c53d805001050210501ec5358d501ad501a05400c501805000053e105020c5358d501ad501a05400c5018f5000f540005020c5358d501ad501a05000c50190501e0541ef5000c5358d501ad501b053c0c53d905020050000541ec5358d501ad501a05020c541805020053c005000c5358d501ad541a05000c5418f5400f500005000c
  | 239 => 0x1e000000635a068000682000400060200782007bc0000010635a068000680000400060000000008400078000635a06800068000001e0601e00000f8400080000635a0680006800003e0063c0000010001e084000635a068000680000020064000780107be0000000635a0680006c0000000064000840000021078000635a06800068000801e0601e08000f0000000200635a0680106800003c0063e0000000
  | 251 => 0x4140841407b14d635406b5406815003140601400014f841408314d635406b540681500314063d4003d50001408314d635406b540681400314064140781507bd400314d635406b5406c14f0314f6414080140001507b14d635406b5406814083150601408014f001400314d635406b550681400315063d5003d40001400314d635406b5406814003140601407c1407bd400314d635406b5406814f0314f60140
  | 255 => 0x10000000000000010000000000d000000000000000000000020003c10000000000d00000000000000f0000f0000004000000100000d0000000000001e000010000000400f000000000d000000001000200000100001000000040008000d000000000000200000000000003c00000000000d00000040000000f0020f0000000000000000000d0000000000001f000000000000000f002000400d
  | _ => 0

private def digit (r j : ℕ) : ℕ := (row r >>> (5*j)) % 32

private def remains (r : ℕ) : Prop := requires (r % 256) ∧ digit (r % 256) (r/256) = 0

private def checkRow (r : ℕ) : Bool :=
  (List.range 256).all
    (fun j => let k := digit r j; (k == 0) || decide (k ≤ 16 ∧ test (256*j+r) k))

set_option maxRecDepth 6144 in
set_option maxHeartbeats 2500000 in
private theorem checked_27 : checkRow 27 = true := by
  decide +kernel

set_option maxRecDepth 6144 in
set_option maxHeartbeats 2500000 in
private theorem checked_31 : checkRow 31 = true := by
  decide +kernel

set_option maxRecDepth 6144 in
set_option maxHeartbeats 2500000 in
private theorem checked_47 : checkRow 47 = true := by
  decide +kernel

set_option maxRecDepth 6144 in
set_option maxHeartbeats 2500000 in
private theorem checked_63 : checkRow 63 = true := by
  decide +kernel

set_option maxRecDepth 6144 in
set_option maxHeartbeats 2500000 in
private theorem checked_71 : checkRow 71 = true := by
  decide +kernel

set_option maxRecDepth 6144 in
set_option maxHeartbeats 2500000 in
private theorem checked_91 : checkRow 91 = true := by
  decide +kernel

set_option maxRecDepth 6144 in
set_option maxHeartbeats 2500000 in
private theorem checked_103 : checkRow 103 = true := by
  decide +kernel

set_option maxRecDepth 6144 in
set_option maxHeartbeats 2500000 in
private theorem checked_111 : checkRow 111 = true := by
  decide +kernel

set_option maxRecDepth 6144 in
set_option maxHeartbeats 2500000 in
private theorem checked_127 : checkRow 127 = true := by
  decide +kernel

set_option maxRecDepth 6144 in
set_option maxHeartbeats 2500000 in
private theorem checked_155 : checkRow 155 = true := by
  decide +kernel

set_option maxRecDepth 6144 in
set_option maxHeartbeats 2500000 in
private theorem checked_159 : checkRow 159 = true := by
  decide +kernel

set_option maxRecDepth 6144 in
set_option maxHeartbeats 2500000 in
private theorem checked_167 : checkRow 167 = true := by
  decide +kernel

set_option maxRecDepth 6144 in
set_option maxHeartbeats 2500000 in
private theorem checked_191 : checkRow 191 = true := by
  decide +kernel

set_option maxRecDepth 6144 in
set_option maxHeartbeats 2500000 in
private theorem checked_207 : checkRow 207 = true := by
  decide +kernel

set_option maxRecDepth 6144 in
set_option maxHeartbeats 2500000 in
private theorem checked_223 : checkRow 223 = true := by
  decide +kernel

set_option maxRecDepth 6144 in
set_option maxHeartbeats 2500000 in
private theorem checked_231 : checkRow 231 = true := by
  decide +kernel

set_option maxRecDepth 6144 in
set_option maxHeartbeats 2500000 in
private theorem checked_239 : checkRow 239 = true := by
  decide +kernel

set_option maxRecDepth 6144 in
set_option maxHeartbeats 2500000 in
private theorem checked_251 : checkRow 251 = true := by
  decide +kernel

set_option maxRecDepth 6144 in
set_option maxHeartbeats 2500000 in
private theorem checked_255 : checkRow 255 = true := by
  decide +kernel

private theorem row_complete (r : ℕ) (hr : r ∈ coarse) : checkRow r = true := by
  simp only [coarse, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checked_27
  · exact checked_31
  · exact checked_47
  · exact checked_63
  · exact checked_71
  · exact checked_91
  · exact checked_103
  · exact checked_111
  · exact checked_127
  · exact checked_155
  · exact checked_159
  · exact checked_167
  · exact checked_191
  · exact checked_207
  · exact checked_223
  · exact checked_231
  · exact checked_239
  · exact checked_251
  · exact checked_255

/-- Residual classes whose first three parity bits come from `n ≡ 3 mod 8`. -/
def H1 : Prop := ∀ n : ℕ, 2048 < n → n%8 = 3 → remains (n%65536) →
  ∃ k : ℕ, let s := ((range k).filter fun i => T^[i] n % 2 = 1).card
    (n-2+2*s)*(3^s)^6 < (n-2)*(2^k)^6

/-- Residual classes whose first three parity bits come from `n ≡ 7 mod 8`. -/
def H2 : Prop := ∀ n : ℕ, 2048 < n → n%8 = 7 → remains (n%65536) →
  ∃ k : ℕ, let s := ((range k).filter fun i => T^[i] n % 2 = 1).card
    (n-2+2*s)*(3^s)^6 < (n-2)*(2^k)^6

theorem main : H1 → H2 → OMA.R_Erdos1135_erdos_1135_R2_H1_R2.H4 := by
  intro h₁ h₂ n hn hn4 hn16 hn32 hn256
  let low := n%256
  let j := n%65536/256
  have hlo : n%65536%256 = low := by dsimp [low]; omega
  have hle : j < 256 := by dsimp [j]; omega
  have hc : requires low := by
    refine ⟨?_,?_,?_,?_,hn256⟩
    · change (n%256)%4 = 3
      omega
    · intro he
      change (n%256)%16 = 3 at he
      exact hn16 (by simp [show n%16 = 3 by omega])
    · intro he
      change (n%256)%32 = 11 at he
      exact hn32 (by simp [show n%32 = 11 by omega])
    · intro he
      change (n%256)%32 = 23 at he
      exact hn32 (by simp [show n%32 = 23 by omega])
  by_cases hk : digit low j = 0
  · have hrem : remains (n%65536) := by
      unfold remains
      rw [hlo]
      exact ⟨hc,hk⟩
    rcases (by omega : n%8 = 3 ∨ n%8 = 7) with h | h
    · exact h₁ n hn h hrem
    · exact h₂ n hn h hrem
  have checked := row_complete low (coarse_complete low (Nat.mod_lt _ (by decide)) hc)
  unfold checkRow at checked
  have h := List.all_eq_true.mp checked j (List.mem_range.mpr hle)
  have hcert : digit low j ≤ 16 ∧ test (256*j+low) (digit low j) := by
    simpa [hk] using h
  have hr : 256*j+low = n%65536 := by dsimp [j,low]; omega
  rw [hr] at hcert
  exact witnessed (b := 16) hn hcert.1 hcert.2

end OMA.R_Erdos1135_erdos_1135_R2_H1_R2_H4_R1
