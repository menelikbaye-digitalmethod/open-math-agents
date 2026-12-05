import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H3_R3

/-! Finite budget-tracked prime-chain forest certificate for Erdos 1052.
Assuming 19 is absent and any one of the twelve target primes is omitted,
each odd prime factor >= 5 of p + 1 appears uniquely in R, partitioning R
into disjoint linear chains rooted at Mersenne and 2^k * 3^e - 1 primes
with total 3-adic budget at most 7. A fixed-point integer dynamic program
over a shared base table and five single-row parent overrides bounds the
abundance strictly below 1601 / 1000 in all twelve cases. -/

namespace OMA.E1052Forest12

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

def q82 : ℕ := 10000000
def q9 : ℕ := 10004000
def q44 : ℕ := 10002748

structure q67 where
  v0 : ℕ
  v1 : ℕ
  v2 : ℕ
  v3 : ℕ
  v4 : ℕ
  v5 : ℕ
  v6 : ℕ
  v7 : ℕ
  deriving DecidableEq

def q67.get (v : q67) : ℕ → ℕ
  | 0 => v.v0
  | 1 => v.v1
  | 2 => v.v2
  | 3 => v.v3
  | 4 => v.v4
  | 5 => v.v5
  | 6 => v.v6
  | _ => v.v7

structure q75 where
  q : ℕ
  cut : ℕ
  w : q67
  deriving DecidableEq

def q55 : List q75 := [
  ⟨5, 106, ⟨12285064, 12441027, 12521741, 12521741, 12521741, 12521741, 12521741, 12521741⟩⟩,
  ⟨11, 112, ⟨11165867, 11229820, 11229820, 11229820, 11229820, 11229820, 11229820, 11229820⟩⟩,
  ⟨23, 495, ⟨10478236, 10549452, 10549452, 10549452, 10549452, 10549452, 10549452, 10549452⟩⟩,
  ⟨29, 922, ⟨10367522, 10434784, 10434784, 10434784, 10434784, 10434784, 10434784, 10434784⟩⟩,
  ⟨31, 132, ⟨10514352, 10516948, 10516948, 10516948, 10516948, 10516948, 10516948, 10516948⟩⟩,
  ⟨43, 7259, ⟨10235378, 10294001, 10294001, 10294001, 10294001, 10294001, 10294001, 10294001⟩⟩,
  ⟨47, 1318, ⟨10228389, 10285715, 10285715, 10285715, 10285715, 10285715, 10285715, 10285715⟩⟩,
  ⟨53, 275, ⟨10269761, 10269761, 10269761, 10269761, 10269761, 10269761, 10269761, 10269761⟩⟩,
  ⟨59, 180, ⟨10283118, 10283118, 10283118, 10283118, 10283118, 10283118, 10283118, 10283118⟩⟩,
  ⟨61, 972, ⟨10185778, 10188293, 10188293, 10188293, 10188293, 10188293, 10188293, 10188293⟩⟩,
  ⟨71, 600, ⟨10176998, 10188680, 10188680, 10188680, 10188680, 10188680, 10188680, 10188680⟩⟩,
  ⟨79, 280, ⟨10237553, 10237553, 10237553, 10237553, 10237553, 10237553, 10237553, 10237553⟩⟩,
  ⟨127, 38764, ⟨10079261, 10105264, 10105264, 10105264, 10105264, 10105264, 10105264, 10105264⟩⟩,
  ⟨137, 741, ⟨10109891, 10109891, 10109891, 10109891, 10109891, 10109891, 10109891, 10109891⟩⟩,
  ⟨157, 546, ⟨10109583, 10109583, 10109583, 10109583, 10109583, 10109583, 10109583, 10109583⟩⟩,
  ⟨173, 804, ⟨10086957, 10086957, 10086957, 10086957, 10086957, 10086957, 10086957, 10086957⟩⟩,
  ⟨191, 1000, ⟨10072481, 10072481, 10072481, 10072481, 10072481, 10072481, 10072481, 10072481⟩⟩,
  ⟨211, 647, ⟨10079580, 10079580, 10079580, 10079580, 10079580, 10079580, 10079580, 10079580⟩⟩,
  ⟨257, 951, ⟨10060046, 10060046, 10060046, 10060046, 10060046, 10060046, 10060046, 10060046⟩⟩,
  ⟨283, 64000, ⟨10035650, 10047170, 10047170, 10047170, 10047170, 10047170, 10047170, 10047170⟩⟩,
  ⟨313, 1471, ⟨10045598, 10045598, 10045598, 10045598, 10045598, 10045598, 10045598, 10045598⟩⟩,
  ⟨367, 1552, ⟨10041642, 10045497, 10045497, 10045497, 10045497, 10045497, 10045497, 10045497⟩⟩,
  ⟨421, 2422, ⟨10032034, 10032034, 10032034, 10032034, 10032034, 10032034, 10032034, 10032034⟩⟩,
  ⟨463, 59566, ⟨10021937, 10028819, 10028819, 10028819, 10028819, 10028819, 10028819, 10028819⟩⟩,
  ⟨487, 21336, ⟨10021491, 10023965, 10023965, 10023965, 10023965, 10023965, 10023965, 10023965⟩⟩,
  ⟨733, 28184, ⟨10014354, 10018199, 10018199, 10018199, 10018199, 10018199, 10018199, 10018199⟩⟩,
  ⟨751, 10564, ⟨10015297, 10015539, 10015539, 10015539, 10015539, 10015539, 10015539, 10015539⟩⟩,
  ⟨1471, 35380, ⟨10007364, 10007364, 10007364, 10007364, 10007364, 10007364, 10007364, 10007364⟩⟩,
  ⟨2161, 8644, ⟨10006943, 10006943, 10006943, 10006943, 10006943, 10006943, 10006943, 10006943⟩⟩,
  ⟨2437, 9748, ⟨10006157, 10006157, 10006157, 10006157, 10006157, 10006157, 10006157, 10006157⟩⟩,
  ⟨5503, 27516, ⟨10002545, 10002545, 10002545, 10002545, 10002545, 10002545, 10002545, 10002545⟩⟩,
  ⟨6007, 64000, ⟨10001978, 10001978, 10001978, 10001978, 10001978, 10001978, 10001978, 10001978⟩⟩,
  ⟨6277, 25108, ⟨10002704, 10002704, 10002704, 10002704, 10002704, 10002704, 10002704, 10002704⟩⟩,
  ⟨6793, 27172, ⟨10002209, 10002209, 10002209, 10002209, 10002209, 10002209, 10002209, 10002209⟩⟩,
  ⟨12553, 64000, ⟨10001110, 10001110, 10001110, 10001110, 10001110, 10001110, 10001110, 10001110⟩⟩,
  ⟨12637, 50548, ⟨10001188, 10001188, 10001188, 10001188, 10001188, 10001188, 10001188, 10001188⟩⟩,
  ⟨15583, 64000, ⟨10000955, 10000955, 10000955, 10000955, 10000955, 10000955, 10000955, 10000955⟩⟩
]

def q15 : ℕ → Option q75
  | 29 => some ⟨5, 109, ⟨12285064, 12339742, 12339742, 12339742, 12339742, 12339742, 12339742, 12339742⟩⟩
  | 43 => some ⟨11, 116, ⟨11098815, 11098815, 11098815, 11098815, 11098815, 11098815, 11098815, 11098815⟩⟩
  | 61 => some ⟨31, 181, ⟨10437276, 10437276, 10437276, 10437276, 10437276, 10437276, 10437276, 10437276⟩⟩
  | 283 => some ⟨71, 14290, ⟨10142265, 10146800, 10156740, 10156740, 10156740, 10156740, 10156740, 10156740⟩⟩
  | 367 => some ⟨23, 2724, ⟨10442478, 10549452, 10549452, 10549452, 10549452, 10549452, 10549452, 10549452⟩⟩
  | _ => none

def q28 : List (ℕ × q75) := [
  (29, ⟨5, 109, ⟨12285064, 12339742, 12339742, 12339742, 12339742, 12339742, 12339742, 12339742⟩⟩),
  (43, ⟨11, 116, ⟨11098815, 11098815, 11098815, 11098815, 11098815, 11098815, 11098815, 11098815⟩⟩),
  (61, ⟨31, 181, ⟨10437276, 10437276, 10437276, 10437276, 10437276, 10437276, 10437276, 10437276⟩⟩),
  (283, ⟨71, 14290, ⟨10142265, 10146800, 10156740, 10156740, 10156740, 10156740, 10156740, 10156740⟩⟩),
  (367, ⟨23, 2724, ⟨10442478, 10549452, 10549452, 10549452, 10549452, 10549452, 10549452, 10549452⟩⟩)
]

def q5 (q : ℕ) : Option q75 :=
  q55.find? (fun r => r.q == q)

def q6 (skip q : ℕ) : Option q75 :=
  match q15 skip with
  | some r => if r.q == q then some r else q5 q
  | none => q5 q

def q12 (a b : ℕ) : ℕ :=
  (a * b + q82 - 1) / q82

def q40 (a : ℕ) : ℕ → ℕ
  | 0 => q82
  | n + 1 => q12 (q40 a n) a

def q46 (q : ℕ) : ℕ :=
  ((q + 1) * q82 + (q - 2)) / (q - 1)

def q10 (skip q : ℕ) : q67 :=
  match q6 skip q with
  | some r => r.w
  | none =>
    let v := q46 q
    ⟨v, v, v, v, v, v, v, v⟩

def q50 : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, n => if n % 3 == 0 then 1 + q50 fuel (n / 3) else 0

def q22 : ℕ → ℕ → ℕ
  | 0, n => n
  | fuel + 1, n => if n % 2 == 0 then q22 fuel (n / 2) else n

def q23 : ℕ → ℕ → ℕ
  | 0, n => n
  | fuel + 1, n => if n % 3 == 0 then q23 fuel (n / 3) else n

def q76 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89]
def q77 : List ℕ := [97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173]
def q78 : List ℕ := [179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251]

def q79 : ℕ := 23768741896345550770650537601358310
def q80 : ℕ := 7008780881790737660918902153322941
def q81 : ℕ := 385775665012409154140882380977413

def q2 : List ℕ := [7, 17, 19, 67, 83, 331, 661]
def q29 : List ℕ := [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251]
def q41 : List ℕ := [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83]

def q25 (p : ℕ) : Bool :=
  if p ≤ 251 then decide p.Prime
  else Nat.gcd p q79 == 1 && Nat.gcd p q80 == 1 && Nat.gcd p q81 == 1

def q54 (skipChk q j : ℕ) : Bool :=
  let p := q * j - 1
  if !q25 p then false
  else if q2.any (fun f => p == f) || p == skipChk then false
  else
    let u := q23 8 (q22 16 j)
    if u == 1 then true
    else
      u % q != 0 &&
      q2.all (fun f => u % f != 0) &&
      u % skipChk != 0 &&
      q29.all (fun r => !(r < q) || u % r != 0) &&
      q41.all (fun r => u % (r * r) != 0)

def q45 (q : ℕ) (rw : q67) (p v3 cp : ℕ) : Bool :=
  match q5 p with
  | some rp => decide ((q + 1) * rp.w.get cp ≤ q * rw.get (v3 + cp))
  | none => decide ((q + 1) * (p + 1) * q82 ≤ q * (p - 1) * rw.get (v3 + cp))

def q62 (q : ℕ) (rw : q67) (p v3 : ℕ) : Bool :=
  (List.range (8 - v3)).all (fun cp => q45 q rw p v3 cp)

def q19 (skipChk : ℕ) (r : q75) : Bool :=
  decide (5 ≤ r.q ∧ 2 ≤ r.cut) &&
  (List.range 8).all (fun c =>
    let w := r.w.get c
    decide ((r.q + 1) * q82 ≤ r.q * w ∧
            (r.q - 1) * w ≤ (r.q + 1) * q82 ∧
            (r.q + 1) * (r.cut + 1) * q82 ≤ r.q * (r.cut - 1) * w)) &&
  (List.range (r.cut / (2 * r.q))).all (fun m =>
    let j := 2 * (m + 1)
    if !q54 skipChk r.q j then true
    else q62 r.q r.w (r.q * j - 1) (q50 7 j))

def q42 : List ℕ := [5, 11, 23, 47, 53, 71, 107, 191, 383, 431, 647, 863, 971, 1151, 2591, 4373]
def q14 : List (ℕ × ℕ) := [(31, 0), (127, 0), (5, 1), (11, 1), (23, 1), (47, 1), (53, 3), (71, 2), (107, 3), (191, 1), (383, 1), (431, 3), (647, 4), (863, 3), (971, 5), (1151, 2), (2591, 4), (4373, 7)]
def targetPrimes : List ℕ := [5, 11, 23, 29, 31, 43, 47, 61, 71, 127, 283, 367]

def q24 (skip : ℕ) : List (ℕ × ℕ) :=
  q14.filter (fun it => it.1 != skip)

def q1 (dp w : q67) (e c : ℕ) : ℕ → ℕ
  | 0 => if e ≤ c then max (dp.get c) (q12 (dp.get (c - e)) (w.get 0)) else dp.get c
  | d + 1 =>
    let prev := q1 dp w e c d
    if e + (d + 1) ≤ c then
      max prev (q12 (dp.get (c - e - (d + 1))) (w.get (d + 1)))
    else prev

def q26 (skip : ℕ) (item : ℕ × ℕ) (dp : q67) : q67 :=
  let w := q10 skip item.1
  let e := item.2
  ⟨q1 dp w e 0 0,
   q1 dp w e 1 1,
   q1 dp w e 2 2,
   q1 dp w e 3 3,
   q1 dp w e 4 4,
   q1 dp w e 5 5,
   q1 dp w e 6 6,
   q1 dp w e 7 7⟩

def q16 (skip : ℕ) : List (ℕ × ℕ) → q67
  | [] => ⟨q82, q82, q82, q82, q82, q82, q82, q82⟩
  | it :: rest => q26 skip it (q16 skip rest)

def q47 (skip c : ℕ) : ℕ :=
  q12 (q12 ((q16 skip (q24 skip)).get c) (q40 q9 (7 - c))) q44

def q30 : Bool :=
  targetPrimes.all (fun s =>
    (List.range 8).all (fun c => decide (1000 * q47 s c < 1601 * q82)))

-- ============================================================
-- Kernel-verified finite certificates
-- ============================================================

private theorem q68 : q79 = q76.prod ∧ q80 = q77.prod ∧ q81 = q78.prod := by
  decide +kernel

private theorem q63 :
    (∀ x ∈ q76, 0 < x ∧ x ≤ 251) ∧
    (∀ x ∈ q77, 0 < x ∧ x ≤ 251) ∧
    (∀ x ∈ q78, 0 < x ∧ x ≤ 251) := by
  decide +kernel

private theorem q56 : ∀ r ∈ q29, r.Prime ∧ r ≠ 2 ∧ r ≠ 3 := by
  decide +kernel

private theorem q60 : ∀ r ∈ q41, r.Prime ∧ r ≠ 2 ∧ r ≠ 3 := by
  decide +kernel

private theorem q57 : ∀ s ∈ targetPrimes, s.Prime ∧ s ≠ 2 ∧ s ≠ 3 := by
  decide +kernel

private theorem q64 : ∀ f ∈ q2, f.Prime ∧ f ≠ 2 ∧ f ≠ 3 := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem q31 : q55.all (q19 7) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem q32 :
    q28.all (fun x => q19 x.1 x.2) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem q52 : q30 = true := by
  decide +kernel

set_option maxRecDepth 20000 in
private theorem q69 :
    ∀ k : Fin 11, ∀ j : Fin 8,
      1 ≤ k.val → 1 ≤ j.val →
      let q := 2 ^ k.val * 3 ^ j.val - 1
      q ≤ 5000 → q25 q = true → q ≠ 2 → q ≠ 3 →
      q ∉ q2 →
      q ∈ q42 := by
  decide +kernel

private theorem q53 :
    ∀ it ∈ q14, it.2 = q50 7 (it.1 + 1) ∧ ¬ 3 ^ 8 ∣ it.1 + 1 := by
  decide +kernel

private theorem q58 :
    ∀ q ∈ q42, q ∈ q14.map Prod.fst := by
  decide +kernel

-- ============================================================
-- Elementary helpers
-- ============================================================

private lemma q33 (a b : ℕ) (hb : 0 < b) : a ≤ b * ((a + b - 1) / b) := by
  have h1 := Nat.div_add_mod (a + b - 1) b
  have h2 := Nat.mod_lt (a + b - 1) hb
  omega

private lemma q20 (a b : ℕ) :
    ((a : ℚ) / q82) * ((b : ℚ) / q82) ≤ (q12 a b : ℚ) / q82 := by
  have hD : (0 : ℚ) < q82 := by norm_num [q82]
  have hnat : a * b ≤ q82 * q12 a b := q33 (a * b) q82 (by decide)
  have hq : ((a * b : ℕ) : ℚ) ≤ ((q82 * q12 a b : ℕ) : ℚ) := by exact_mod_cast hnat
  push_cast at hq
  rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hD hD) hD]
  nlinarith

private lemma q51 (a : ℕ) : ∀ n : ℕ,
    ((a : ℚ) / q82) ^ n ≤ (q40 a n : ℚ) / q82
  | 0 => by simp [q40, q82]
  | n + 1 => by
    rw [pow_succ, q40]
    have ha : (0 : ℚ) ≤ (a : ℚ) / q82 := by positivity
    exact (mul_le_mul_of_nonneg_right (q51 a n) ha).trans (q20 _ _)

private lemma q71 {q : ℕ} (hq : 2 ≤ q) :
    ((q : ℚ) + 1) / ((q : ℚ) - 1) ≤ (q46 q : ℚ) / q82 := by
  have hq1 : 0 < q - 1 := by omega
  have hnat : (q + 1) * q82 ≤ (q - 1) * q46 q := by
    have h := q33 ((q + 1) * q82) (q - 1) hq1
    have heq : (q + 1) * q82 + (q - 1) - 1 = (q + 1) * q82 + (q - 2) := by omega
    rw [heq] at h
    exact h
  have hq' : (((q + 1) * q82 : ℕ) : ℚ) ≤ (((q - 1) * q46 q : ℕ) : ℚ) := by exact_mod_cast hnat
  have hq2 : (2 : ℚ) ≤ q := by exact_mod_cast hq
  have hsub : ((q - 1 : ℕ) : ℚ) = (q : ℚ) - 1 := Nat.cast_sub (by omega)
  push_cast at hq'
  rw [hsub] at hq'
  rw [div_le_div_iff₀ (by linarith) (by norm_num [q82])]
  linarith

private lemma q37 : ∀ fuel n : ℕ, q22 fuel n ∣ n
  | 0, _ => dvd_rfl
  | fuel + 1, n => by
    unfold q22
    by_cases h : (n % 2 == 0) = true
    · simp only [h, ↓reduceIte]
      have h2 : 2 ∣ n := Nat.dvd_of_mod_eq_zero (by simpa using h)
      exact (q37 fuel (n / 2)).trans (Nat.div_dvd_of_dvd h2)
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
      exact dvd_rfl

private lemma q38 : ∀ fuel n : ℕ, q23 fuel n ∣ n
  | 0, _ => dvd_rfl
  | fuel + 1, n => by
    unfold q23
    by_cases h : (n % 3 == 0) = true
    · simp only [h, ↓reduceIte]
      have h3 : 3 ∣ n := Nat.dvd_of_mod_eq_zero (by simpa using h)
      exact (q38 fuel (n / 3)).trans (Nat.div_dvd_of_dvd h3)
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
      exact dvd_rfl

private lemma q59 : ∀ fuel n : ℕ, n ≠ 0 → n.factorization 3 ≤ fuel →
    q50 fuel n = n.factorization 3
  | 0, n, _, hle => by simp [q50]; omega
  | fuel + 1, n, hn, hle => by
    unfold q50
    by_cases h : n % 3 = 0
    · have hb : (n % 3 == 0) = true := beq_iff_eq.mpr h
      simp only [hb, ↓reduceIte]
      have h3 : 3 ∣ n := Nat.dvd_of_mod_eq_zero h
      have hdiv0 : n / 3 ≠ 0 := by
        have := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) h3
        omega
      have hmul : 3 * (n / 3) = n := Nat.mul_div_cancel' h3
      have hfac : n.factorization 3 = 1 + (n / 3).factorization 3 := by
        conv_lhs => rw [← hmul]
        rw [Nat.factorization_mul (by decide) hdiv0, Finsupp.add_apply,
          Nat.Prime.factorization_self Nat.prime_three]
      rw [q59 fuel (n / 3) hdiv0 (by omega), hfac]
    · have hb : (n % 3 == 0) = false := beq_false_of_ne h
      simp only [hb, Bool.false_eq_true, ↓reduceIte]
      have hnd : ¬ 3 ∣ n := fun hd => h (Nat.mod_eq_zero_of_dvd hd)
      exact (Nat.factorization_eq_zero_of_not_dvd hnd).symm

private lemma q4 : ∀ l : List ℕ, (∀ x ∈ l, 0 < x ∧ x ≤ 251) →
    ∀ {p : ℕ}, p.Prime → 251 < p → p.Coprime l.prod
  | [], _, p, _, _ => Nat.coprime_one_right p
  | x :: xs, hl, p, hp, hgt => by
    rw [List.prod_cons]
    have hx := hl x List.mem_cons_self
    have hcx : p.Coprime x := hp.coprime_iff_not_dvd.mpr fun hd => by
      have := Nat.le_of_dvd hx.1 hd
      omega
    exact hcx.mul_right (q4 xs (fun y hy => hl y (List.mem_cons_of_mem _ hy)) hp hgt)

private lemma q13 {p : ℕ} (hp : p.Prime) : q25 p = true := by
  unfold q25
  split_ifs with h
  · exact decide_eq_true hp
  · have hgt : 251 < p := by omega
    have h1 : p.Coprime q79 := by rw [q68.1]; exact q4 q76 q63.1 hp hgt
    have h2 : p.Coprime q80 := by rw [q68.2.1]; exact q4 q77 q63.2.1 hp hgt
    have h3 : p.Coprime q81 := by rw [q68.2.2]; exact q4 q78 q63.2.2 hp hgt
    simp [Nat.Coprime] at h1 h2 h3
    simp [h1, h2, h3]

private lemma q39 {q : ℕ} {r : q75} (h : q5 q = some r) :
    r ∈ q55 ∧ r.q = q := by
  unfold q5 at h
  exact ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

private lemma q34 {skip : ℕ} {r : q75} (h : q15 skip = some r) :
    (skip, r) ∈ q28 ∧ (r.q = 5 ∨ r.q = 11 ∨ r.q = 23 ∨ r.q = 31 ∨ r.q = 71) := by
  unfold q15 at h
  split at h <;> cases h <;> decide

private lemma q3 :
    ∀ q : Fin 73, q.val.Prime → q.val ≠ 2 → q.val ≠ 3 →
      ¬ q.val ∣ 6 ∧ ¬ q.val ∣ 12 ∧ ¬ q.val ∣ 24 ∧ ¬ q.val ∣ 32 ∧ ¬ q.val ∣ 72 := by
  decide +kernel

private lemma q18 {p q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hq3 : q ≠ 3)
    (hd : q ∣ p + 1) : p ≠ 5 ∧ p ≠ 11 ∧ p ≠ 23 ∧ p ≠ 31 ∧ p ≠ 71 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rintro rfl <;>
    have hle : q < 73 := by have := Nat.le_of_dvd (by decide) hd; omega
  · exact (q3 ⟨q, hle⟩ hq hq2 hq3).1 hd
  · exact (q3 ⟨q, hle⟩ hq hq2 hq3).2.1 hd
  · exact (q3 ⟨q, hle⟩ hq hq2 hq3).2.2.1 hd
  · exact (q3 ⟨q, hle⟩ hq hq2 hq3).2.2.2.1 hd
  · exact (q3 ⟨q, hle⟩ hq hq2 hq3).2.2.2.2 hd

private lemma q11 {skip p q : ℕ}
    (hq : q.Prime) (hq2 : q ≠ 2) (hq3 : q ≠ 3) (hd : q ∣ p + 1) :
    q6 skip p = q5 p := by
  unfold q6
  cases ho : q15 skip with
  | none => rfl
  | some ro =>
    obtain ⟨_, hro⟩ := q34 ho
    have hne := q18 hq hq2 hq3 hd
    have hneq : ro.q ≠ p := by omega
    have hb : (ro.q == p) = false := beq_false_of_ne hneq
    simp [hb]

-- ============================================================
-- Divisibility facts from (∏ p ∈ R, p + 1) ∣ 2^b * 2187 * ∏ p ∈ R, p
-- ============================================================

private theorem q73 {b : ℕ} {R : Finset ℕ}
    (hR : ∀ p ∈ R, p.Prime ∧ p ≠ 2 ∧ p ≠ 3 ∧ p ∉ ({7,17,67,83,331,661} : Finset ℕ))
    (hdvd : (∏ p ∈ R, (p + 1)) ∣ 2 ^ b * 2187 * ∏ p ∈ R, p) :
    (∑ p ∈ R, (p + 1).factorization 3 ≤ 7) ∧
    (∀ q, q.Prime → q ≠ 2 → q ≠ 3 →
      ∑ p ∈ R, (p + 1).factorization q ≤ if q ∈ R then 1 else 0) := by
  have h1ne : ∏ p ∈ R, (p + 1) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p _ => Nat.succ_ne_zero p
  have hpne : ∏ p ∈ R, p ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp => (hR p hp).1.ne_zero
  have hrhsne : 2 ^ b * 2187 * ∏ p ∈ R, p ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero b (by decide)) (by decide)) hpne
  have hle := (Nat.factorization_le_iff_dvd h1ne hrhsne).mpr hdvd
  have hlhs (q : ℕ) : (∏ p ∈ R, (p + 1)).factorization q = ∑ p ∈ R, (p + 1).factorization q := by
    rw [Nat.factorization_prod (fun p _ => Nat.succ_ne_zero p), Finsupp.finsetSum_apply]
  have hprod_fac (q : ℕ) (hq : q.Prime) :
      (∏ p ∈ R, p).factorization q = if q ∈ R then 1 else 0 := by
    rw [Nat.factorization_prod (fun p hp => (hR p hp).1.ne_zero), Finsupp.finsetSum_apply]
    have hcongr : ∑ p ∈ R, p.factorization q = ∑ p ∈ R, if p = q then 1 else 0 := by
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [(hR p hp).1.factorization, Finsupp.single_apply]
    rw [hcongr]
    simp
  have hrhs_fac (q : ℕ) :
      (2 ^ b * 2187 * ∏ p ∈ R, p).factorization q =
      (2 ^ b).factorization q + (3 ^ 7).factorization q + (∏ p ∈ R, p).factorization q := by
    have h2187 : (2187 : ℕ) = 3 ^ 7 := by decide
    rw [h2187, Nat.factorization_mul (mul_ne_zero (pow_ne_zero b (by decide)) (by decide)) hpne,
      Nat.factorization_mul (pow_ne_zero b (by decide)) (by decide)]
    simp [Finsupp.add_apply]
  constructor
  · have h3 := hle 3
    rw [hlhs 3, hrhs_fac 3, Nat.Prime.factorization_pow Nat.prime_two,
      Nat.Prime.factorization_pow Nat.prime_three, hprod_fac 3 Nat.prime_three] at h3
    have h3not : 3 ∉ R := fun h => (hR 3 h).2.2.1 rfl
    simp [h3not] at h3
    exact h3
  · intro q hq hq2 hq3
    have hqle := hle q
    rw [hlhs q, hrhs_fac q, Nat.Prime.factorization_pow Nat.prime_two,
      Nat.Prime.factorization_pow Nat.prime_three, hprod_fac q hq] at hqle
    simp [hq2.symm, hq3.symm] at hqle
    exact hqle

-- ============================================================
-- Budget-aware path bound
-- ============================================================

private theorem q48 (g e : ℕ → ℕ) (β : ℕ → ℕ → ℚ) (M : ℕ) :
    ∀ (n : ℕ) (P : Finset ℕ), P.card = n →
    (∀ p ∈ P, 0 < p) →
    (∀ p ∈ P, g p ∈ P → g p < p) →
    (∀ p ∈ P, ∀ p' ∈ P, g p ∈ P → g p = g p' → p = p') →
    ∑ p ∈ P, e p ≤ M →
    (∀ p ∈ P, ∀ c, 1 + 1 / (p : ℚ) ≤ β p c) →
    (∀ p ∈ P, g p ∈ P → ∀ c, e p + c ≤ M → (1 + 1 / ((g p : ℕ) : ℚ)) * β p c ≤ β (g p) (e p + c)) →
    ∃ d : ℕ → ℕ,
      (∑ q ∈ P.filter (fun q => g q ∉ P), (e q + d q) = ∑ p ∈ P, e p) ∧
      ∏ p ∈ P, (1 + 1 / (p : ℚ)) ≤ ∏ q ∈ P.filter (fun q => g q ∉ P), β q (d q) := by
  intro n
  induction n with
  | zero =>
    intro P hP _ _ _ _ _ _
    rw [Finset.card_eq_zero.mp hP]
    exact ⟨fun _ => 0, by simp, by simp⟩
  | succ n ih =>
    intro P hcard hpos hlt hinj hsum hβ hstep
    have hne : P.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨q, hqP, hqmin⟩ : ∃ q ∈ P, ∀ p ∈ P, q ≤ p :=
      ⟨P.min' hne, Finset.min'_mem P hne, fun p hp => Finset.min'_le P p hp⟩
    have hgq : g q ∉ P := fun h => absurd (hqmin _ h) (not_le.mpr (hlt q hqP h))
    have hβpos : ∀ p ∈ P, ∀ c, 0 < β p c := fun p hp c => by
      have h0 : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
      linarith [hβ p hp c]
    have hmem : ∀ x, x ∈ P.erase q → x ∈ P := fun x hx => Finset.mem_of_mem_erase hx
    have hsum' : ∑ p ∈ P.erase q, e p ≤ M :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset q P) (fun _ _ _ => Nat.zero_le _)).trans hsum
    obtain ⟨d', hdsum', hdprod'⟩ := ih (P.erase q)
      (by rw [Finset.card_erase_of_mem hqP, hcard]; rfl)
      (fun p hp => hpos p (hmem p hp))
      (fun p hp hg => hlt p (hmem p hp) (hmem _ hg))
      (fun p hp p' hp' hg he => hinj p (hmem p hp) p' (hmem p' hp') (hmem _ hg) he)
      hsum'
      (fun p hp c => hβ p (hmem p hp) c)
      (fun p hp hg c hc => hstep p (hmem p hp) (hmem _ hg) c hc)
    have hqL : q ∈ P.filter (fun x => g x ∉ P) := Finset.mem_filter.mpr ⟨hqP, hgq⟩
    have hq0 : (0 : ℚ) ≤ 1 + 1 / (q : ℚ) := by positivity
    have hPsplit : e q + ∑ p ∈ P.erase q, e p = ∑ p ∈ P, e p :=
      Finset.add_sum_erase P e hqP
    by_cases hpar : ∃ p ∈ P, g p = q
    · obtain ⟨p, hpP, hpq⟩ := hpar
      have hpne : p ≠ q := by
        intro h
        have := hlt p hpP (hpq ▸ hqP)
        omega
      have hset : (P.erase q).filter (fun x => g x ∉ P.erase q) =
          insert p ((P.filter (fun x => g x ∉ P)).erase q) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_insert, not_and]
        constructor
        · rintro ⟨⟨hxq, hxP⟩, hx⟩
          by_cases hgx : g x = q
          · left
            exact (hinj p hpP x hxP (hpq ▸ hqP) (hpq.trans hgx.symm)).symm
          · right
            exact ⟨hxq, hxP, fun h => hx hgx h⟩
        · rintro (rfl | ⟨hxq, hxP, hx⟩)
          · exact ⟨⟨hpne, hpP⟩, fun h => absurd hpq h⟩
          · exact ⟨⟨hxq, hxP⟩, fun _ h => hx h⟩
      have hnotin : p ∉ (P.filter (fun x => g x ∉ P)).erase q := by
        intro h
        exact (Finset.mem_filter.mp (Finset.mem_of_mem_erase h)).2 (hpq ▸ hqP)
      let d : ℕ → ℕ := fun x => if x = q then e p + d' p else d' x
      have hdeq : ∀ x ∈ (P.filter (fun x => g x ∉ P)).erase q, d x = d' x := fun x hx =>
        if_neg (Finset.ne_of_mem_erase hx)
      have hrest0 : 0 ≤ ∏ x ∈ (P.filter (fun x => g x ∉ P)).erase q, β x (d' x) :=
        Finset.prod_nonneg fun x hx =>
          (hβpos x (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx)).1 _).le
      have hcostp : e p + d' p ≤ M := by
        have hpL' : p ∈ (P.erase q).filter (fun x => g x ∉ P.erase q) := by
          rw [hset]; exact Finset.mem_insert_self _ _
        have h1 : e p + d' p ≤ ∑ x ∈ (P.erase q).filter (fun x => g x ∉ P.erase q), (e x + d' x) :=
          Finset.single_le_sum (f := fun x => e x + d' x) (fun _ _ => Nat.zero_le _) hpL'
        omega
      refine ⟨d, ?_, ?_⟩
      · rw [← Finset.add_sum_erase _ _ hqL]
        have hsumcongr : ∑ x ∈ (P.filter (fun x => g x ∉ P)).erase q, (e x + d x) =
            ∑ x ∈ (P.filter (fun x => g x ∉ P)).erase q, (e x + d' x) :=
          Finset.sum_congr rfl fun x hx => by rw [hdeq x hx]
        rw [hsumcongr]
        have hdsum'' : (e p + d' p) + ∑ x ∈ (P.filter (fun x => g x ∉ P)).erase q, (e x + d' x) =
            ∑ x ∈ P.erase q, e x := by
          rw [← Finset.sum_insert (f := fun x => e x + d' x) hnotin, ← hset]
          exact hdsum'
        have hdq : d q = e p + d' p := if_pos rfl
        omega
      · have hprodcongr : ∏ x ∈ (P.filter (fun x => g x ∉ P)).erase q, β x (d' x) =
            ∏ x ∈ (P.filter (fun x => g x ∉ P)).erase q, β x (d x) :=
          Finset.prod_congr rfl fun x hx => by rw [hdeq x hx]
        calc ∏ x ∈ P, (1 + 1 / (x : ℚ))
            = (1 + 1 / (q : ℚ)) * ∏ x ∈ P.erase q, (1 + 1 / (x : ℚ)) :=
              (Finset.mul_prod_erase P (fun x : ℕ => (1 + 1 / (x : ℚ))) hqP).symm
          _ ≤ (1 + 1 / (q : ℚ)) * ∏ x ∈ (P.erase q).filter (fun x => g x ∉ P.erase q), β x (d' x) :=
              mul_le_mul_of_nonneg_left hdprod' hq0
          _ = ((1 + 1 / (q : ℚ)) * β p (d' p)) * ∏ x ∈ (P.filter (fun x => g x ∉ P)).erase q, β x (d' x) := by
              rw [hset, Finset.prod_insert hnotin, mul_assoc]
          _ ≤ β q (e p + d' p) * ∏ x ∈ (P.filter (fun x => g x ∉ P)).erase q, β x (d' x) := by
              refine mul_le_mul_of_nonneg_right ?_ hrest0
              have := hstep p hpP (hpq ▸ hqP) (d' p) hcostp
              rwa [hpq] at this
          _ = β q (d q) * ∏ x ∈ (P.filter (fun x => g x ∉ P)).erase q, β x (d x) := by
              rw [hprodcongr]; simp [d]
          _ = ∏ x ∈ P.filter (fun x => g x ∉ P), β x (d x) :=
              Finset.mul_prod_erase _ (fun x => β x (d x)) hqL
    · have hset : (P.erase q).filter (fun x => g x ∉ P.erase q) =
          (P.filter (fun x => g x ∉ P)).erase q := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_erase, not_and]
        constructor
        · rintro ⟨⟨hxq, hxP⟩, hx⟩
          exact ⟨hxq, hxP, fun h => hx (fun hgx => hpar ⟨x, hxP, hgx⟩) h⟩
        · rintro ⟨hxq, hxP, hx⟩
          exact ⟨⟨hxq, hxP⟩, fun _ h => hx h⟩
      let d : ℕ → ℕ := fun x => if x = q then 0 else d' x
      have hdeq : ∀ x ∈ (P.filter (fun x => g x ∉ P)).erase q, d x = d' x := fun x hx =>
        if_neg (Finset.ne_of_mem_erase hx)
      have hrest0 : 0 ≤ ∏ x ∈ (P.filter (fun x => g x ∉ P)).erase q, β x (d' x) :=
        Finset.prod_nonneg fun x hx =>
          (hβpos x (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx)).1 _).le
      refine ⟨d, ?_, ?_⟩
      · rw [← Finset.add_sum_erase _ _ hqL]
        have hsumcongr : ∑ x ∈ (P.filter (fun x => g x ∉ P)).erase q, (e x + d x) =
            ∑ x ∈ (P.filter (fun x => g x ∉ P)).erase q, (e x + d' x) :=
          Finset.sum_congr rfl fun x hx => by rw [hdeq x hx]
        rw [hsumcongr, ← hset, hdsum']
        have hdq : d q = 0 := if_pos rfl
        omega
      · have hprodcongr : ∏ x ∈ (P.filter (fun x => g x ∉ P)).erase q, β x (d' x) =
            ∏ x ∈ (P.filter (fun x => g x ∉ P)).erase q, β x (d x) :=
          Finset.prod_congr rfl fun x hx => by rw [hdeq x hx]
        calc ∏ x ∈ P, (1 + 1 / (x : ℚ))
            = (1 + 1 / (q : ℚ)) * ∏ x ∈ P.erase q, (1 + 1 / (x : ℚ)) :=
              (Finset.mul_prod_erase P (fun x : ℕ => (1 + 1 / (x : ℚ))) hqP).symm
          _ ≤ (1 + 1 / (q : ℚ)) * ∏ x ∈ (P.erase q).filter (fun x => g x ∉ P.erase q), β x (d' x) :=
              mul_le_mul_of_nonneg_left hdprod' hq0
          _ = (1 + 1 / (q : ℚ)) * ∏ x ∈ (P.filter (fun x => g x ∉ P)).erase q, β x (d' x) := by
              rw [hset]
          _ ≤ β q 0 * ∏ x ∈ (P.filter (fun x => g x ∉ P)).erase q, β x (d' x) :=
              mul_le_mul_of_nonneg_right (hβ q hqP 0) hrest0
          _ = β q (d q) * ∏ x ∈ (P.filter (fun x => g x ∉ P)).erase q, β x (d x) := by
              rw [hprodcongr]; simp [d]
          _ = ∏ x ∈ P.filter (fun x => g x ∉ P), β x (d x) :=
              Finset.mul_prod_erase _ (fun x => β x (d x)) hqL

-- ============================================================
-- β definition, bounds, and step lemma
-- ============================================================

def β (skip q c : ℕ) : ℚ :=
  match q6 skip q with
  | some r => (r.w.get c : ℚ) / (q82 : ℚ)
  | none => ((q : ℚ) + 1) / ((q : ℚ) - 1)

private lemma q7 {skip q : ℕ} {r : q75}
    (h : q6 skip q = some r) :
    r.q = q ∧ (q19 7 r = true ∨ q19 skip r = true) := by
  unfold q6 at h
  cases ho : q15 skip with
  | none =>
    simp [ho] at h
    obtain ⟨hmem, hq⟩ := q39 h
    exact ⟨hq, Or.inl (List.all_eq_true.mp q31 r hmem)⟩
  | some ro =>
    simp only [ho] at h
    by_cases he : (ro.q == q) = true
    · simp [he] at h
      subst h
      have hq : ro.q = q := beq_iff_eq.mp he
      obtain ⟨hmem, _⟩ := q34 ho
      exact ⟨hq, Or.inr (List.all_eq_true.mp q32 (skip, ro) hmem)⟩
    · simp [he] at h
      obtain ⟨hmem, hq⟩ := q39 h
      exact ⟨hq, Or.inl (List.all_eq_true.mp q31 r hmem)⟩

private lemma q65 (v : q67) (c : ℕ) : v.get c = v.get (min c 7) := by
  match c with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 => rfl
  | c + 7 => simp [q67.get]

private lemma q17 {skipChk : ℕ} {r : q75} (h : q19 skipChk r = true) :
    5 ≤ r.q ∧ 2 ≤ r.cut ∧
    (∀ c : ℕ, (r.q + 1) * q82 ≤ r.q * r.w.get c ∧
              (r.q - 1) * r.w.get c ≤ (r.q + 1) * q82 ∧
              (r.q + 1) * (r.cut + 1) * q82 ≤ r.q * (r.cut - 1) * r.w.get c) := by
  unfold q19 at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  refine ⟨h.1.1.1, h.1.1.2, fun c => ?_⟩
  rw [q65]
  exact h.1.2 (min c 7) (by omega)

private lemma q27 {skip q : ℕ} (hq : 2 ≤ q) (c : ℕ) :
    1 + 1 / (q : ℚ) ≤ β skip q c ∧ β skip q c ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := by
  unfold β
  cases hl : q6 skip q with
  | none => exact ⟨one_add_le_B hq, le_refl _⟩
  | some r =>
    obtain ⟨hrq, hok⟩ := q7 hl
    subst hrq
    have hchk : 5 ≤ r.q ∧ 2 ≤ r.cut ∧
        (∀ k, (r.q + 1) * q82 ≤ r.q * r.w.get k ∧ (r.q - 1) * r.w.get k ≤ (r.q + 1) * q82 ∧
              (r.q + 1) * (r.cut + 1) * q82 ≤ r.q * (r.cut - 1) * r.w.get k) := by
      rcases hok with h | h
      · exact q17 h
      · exact q17 h
    obtain ⟨hlo, hhi, _⟩ := hchk.2.2 c
    have hq5 : (5 : ℚ) ≤ r.q := by exact_mod_cast hchk.1
    have hD : (0 : ℚ) < q82 := by norm_num [q82]
    have hlo' : (((r.q + 1) * q82 : ℕ) : ℚ) ≤ ((r.q * r.w.get c : ℕ) : ℚ) := by exact_mod_cast hlo
    have hhi' : (((r.q - 1) * r.w.get c : ℕ) : ℚ) ≤ (((r.q + 1) * q82 : ℕ) : ℚ) := by exact_mod_cast hhi
    have hsub : ((r.q - 1 : ℕ) : ℚ) = (r.q : ℚ) - 1 := Nat.cast_sub (by omega)
    push_cast at hlo' hhi'
    rw [hsub] at hhi'
    constructor
    · have e : (1 : ℚ) + 1 / (r.q : ℚ) = ((r.q : ℚ) + 1) / r.q := by field_simp
      rw [e, div_le_div_iff₀ (by linarith) hD]
      linarith
    · rw [div_le_div_iff₀ hD (by linarith)]
      linarith

private lemma q61 (skip q c : ℕ) (hq : 2 ≤ q) :
    β skip q c ≤ ((q10 skip q).get c : ℚ) / (q82 : ℚ) := by
  unfold β q10
  cases hl : q6 skip q with
  | some r => exact le_refl _
  | none =>
    have hget : (q67.mk (q46 q) (q46 q) (q46 q) (q46 q) (q46 q) (q46 q) (q46 q) (q46 q)).get c = q46 q := by
      match c with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 => rfl
      | c + 7 => rfl
    rw [hget]
    exact q71 hq

private lemma q49 {R : Finset ℕ} {skipChk p q j : ℕ}
    (hR : ∀ x ∈ R, x.Prime ∧ x ≠ 2 ∧ x ≠ 3 ∧ x ∉ ({7,17,67,83,331,661} : Finset ℕ))
    (h19 : 19 ∉ R)
    (hskipChk : skipChk.Prime ∧ skipChk ≠ 2 ∧ skipChk ≠ 3 ∧ skipChk ∉ R)
    (hmem_dvd : ∀ r, r.Prime → r ≠ 2 → r ≠ 3 → r ∣ p + 1 → r ∈ R)
    (hnsq : ∀ r, r.Prime → r ≠ 2 → r ≠ 3 → ¬ r * r ∣ p + 1)
    (hmin : ∀ r, r.Prime → r ≠ 2 → r ≠ 3 → r ∣ p + 1 → q ≤ r)
    (hpR : p ∈ R) (hqR : q ∈ R) (heq : p + 1 = q * j) :
    q54 skipChk q j = true := by
  have hp := (hR p hpR).1
  have hq := (hR q hqR).1
  have hp_eq : q * j - 1 = p := by omega
  unfold q54
  simp only [hp_eq, q13 hp, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have hp_not_forb : q2.any (fun f => p == f) = false := by
    rw [List.any_eq_false]
    intro f hf
    simp only [beq_iff_eq]
    intro hpf
    subst hpf
    have hforb := (hR p hpR).2.2.2
    simp [q2] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hforb (by decide)
    · exact hforb (by decide)
    · exact h19 hpR
    · exact hforb (by decide)
    · exact hforb (by decide)
    · exact hforb (by decide)
    · exact hforb (by decide)
  have hp_ne_skip : (p == skipChk) = false := beq_false_of_ne (fun h => hskipChk.2.2.2 (h ▸ hpR))
  simp only [hp_not_forb, hp_ne_skip, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  set u := q23 8 (q22 16 j)
  by_cases hu1 : (u == 1) = true
  · simp [hu1]
  · simp only [hu1, Bool.false_eq_true, ↓reduceIte]
    have huj : u ∣ j := (q38 8 _).trans (q37 16 j)
    have hup : u ∣ p + 1 := huj.trans ⟨q, by rw [heq, mul_comm]⟩
    have huq : (u % q != 0) = true := by
      simp only [bne_iff_ne, ne_eq]
      intro h0
      have hqu : q ∣ u := Nat.dvd_of_mod_eq_zero h0
      have hqj : q ∣ j := hqu.trans huj
      exact hnsq q hq (hR q hqR).2.1 (hR q hqR).2.2.1 (by rw [heq]; exact mul_dvd_mul_left q hqj)
    have huf : q2.all (fun f => u % f != 0) = true := by
      rw [List.all_eq_true]
      intro f hf
      obtain ⟨hfp, hf2, hf3⟩ := q64 f hf
      simp only [bne_iff_ne, ne_eq]
      intro h0
      have hfd : f ∣ p + 1 := (Nat.dvd_of_mod_eq_zero h0).trans hup
      have hfR : f ∈ R := hmem_dvd f hfp hf2 hf3 hfd
      have hforb := (hR f hfR).2.2.2
      simp [q2] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hforb (by decide)
      · exact hforb (by decide)
      · exact h19 hfR
      · exact hforb (by decide)
      · exact hforb (by decide)
      · exact hforb (by decide)
      · exact hforb (by decide)
    have hus : (u % skipChk != 0) = true := by
      simp only [bne_iff_ne, ne_eq]
      intro h0
      have hsd : skipChk ∣ p + 1 := (Nat.dvd_of_mod_eq_zero h0).trans hup
      exact hskipChk.2.2.2 (hmem_dvd skipChk hskipChk.1 hskipChk.2.1 hskipChk.2.2.1 hsd)
    have hur : q29.all (fun r => !(r < q) || u % r != 0) = true := by
      rw [List.all_eq_true]
      intro r hr
      obtain ⟨hrp, hr2, hr3⟩ := q56 r hr
      by_cases hlt : r < q
      · simp only [decide_eq_true hlt, Bool.not_true, Bool.false_or, bne_iff_ne, ne_eq]
        intro h0
        have hrd : r ∣ p + 1 := (Nat.dvd_of_mod_eq_zero h0).trans hup
        have := hmin r hrp hr2 hr3 hrd
        omega
      · simp [hlt]
    have husq : q41.all (fun r => u % (r * r) != 0) = true := by
      rw [List.all_eq_true]
      intro r hr
      obtain ⟨hrp, hr2, hr3⟩ := q60 r hr
      simp only [bne_iff_ne, ne_eq]
      intro h0
      have hrd : r * r ∣ p + 1 := (Nat.dvd_of_mod_eq_zero h0).trans hup
      exact hnsq r hrp hr2 hr3 hrd
    simp [huq, huf, hus, hur, husq]

private lemma q74 {R : Finset ℕ} {skip p q c : ℕ}
    (hR : ∀ x ∈ R, x.Prime ∧ x ≠ 2 ∧ x ≠ 3 ∧ x ∉ ({7,17,67,83,331,661} : Finset ℕ))
    (h19 : 19 ∉ R)
    (hskip : skip.Prime ∧ skip ≠ 2 ∧ skip ≠ 3 ∧ skip ∉ R)
    (hmem_dvd : ∀ r, r.Prime → r ≠ 2 → r ≠ 3 → r ∣ p + 1 → r ∈ R)
    (hnsq : ∀ r, r.Prime → r ≠ 2 → r ≠ 3 → ¬ r * r ∣ p + 1)
    (hmin : ∀ r, r.Prime → r ≠ 2 → r ≠ 3 → r ∣ p + 1 → q ≤ r)
    (hpR : p ∈ R) (hqR : q ∈ R) (hd : q ∣ p + 1)
    (hc : (p + 1).factorization 3 + c ≤ 7) :
    (1 + 1 / (q : ℚ)) * β skip p c ≤ β skip q ((p + 1).factorization 3 + c) := by
  have hp := (hR p hpR).1
  have hq := (hR q hqR).1
  have hq2 := (hR q hqR).2.1
  have hq3 := (hR q hqR).2.2.1
  have h2q : 2 * q ≤ p + 1 := two_mul_le hq hq2 hp (hR p hpR).2.1 hd
  cases hl : q6 skip q with
  | none =>
    have hβq : β skip q ((p + 1).factorization 3 + c) = ((q : ℚ) + 1) / ((q : ℚ) - 1) := by
      simp [β, hl]
    rw [hβq]
    have h0 : (0 : ℚ) ≤ 1 + 1 / (q : ℚ) := by positivity
    exact (mul_le_mul_of_nonneg_left (q27 hp.two_le c).2 h0).trans (B_step hq.two_le h2q)
  | some r =>
    obtain ⟨hrq, hchk_or⟩ := q7 hl
    have hβq : β skip q ((p + 1).factorization 3 + c) = (r.w.get ((p + 1).factorization 3 + c) : ℚ) / (q82 : ℚ) := by
      simp [β, hl]
    rw [hβq]
    have hskip7 : (7 : ℕ).Prime ∧ (7 : ℕ) ≠ 2 ∧ (7 : ℕ) ≠ 3 ∧ 7 ∉ R :=
      ⟨by decide, by decide, by decide, fun h => (hR 7 h).2.2.2 (by decide)⟩
    obtain ⟨skipChk, hskipChk, hchk⟩ : ∃ sc, (sc.Prime ∧ sc ≠ 2 ∧ sc ≠ 3 ∧ sc ∉ R) ∧ q19 sc r = true := by
      rcases hchk_or with h | h
      · exact ⟨7, hskip7, h⟩
      · exact ⟨skip, hskip, h⟩
    have hrb := q17 hchk
    have hq5 : (5 : ℚ) ≤ q := by rw [← hrq]; exact_mod_cast hrb.1
    have hD : (0 : ℚ) < q82 := by norm_num [q82]
    by_cases hbig : r.cut ≤ p
    · have hcut2 : 2 ≤ r.cut := hrb.2.1
      have hB : β skip p c ≤ ((r.cut : ℚ) + 1) / ((r.cut : ℚ) - 1) :=
        (q27 hp.two_le c).2.trans (B_anti hcut2 hbig)
      have h0 : (0 : ℚ) ≤ 1 + 1 / (q : ℚ) := by positivity
      refine (mul_le_mul_of_nonneg_left hB h0).trans ?_
      have htail := (hrb.2.2 ((p + 1).factorization 3 + c)).2.2
      rw [hrq] at htail
      have htail' : (((q + 1) * (r.cut + 1) * q82 : ℕ) : ℚ) ≤
          ((q * (r.cut - 1) * r.w.get ((p + 1).factorization 3 + c) : ℕ) : ℚ) := by
        exact_mod_cast htail
      have hsub : ((r.cut - 1 : ℕ) : ℚ) = (r.cut : ℚ) - 1 := Nat.cast_sub (by omega)
      have hcutq : (2 : ℚ) ≤ r.cut := by exact_mod_cast hcut2
      push_cast at htail'
      rw [hsub] at htail'
      have e : (1 : ℚ) + 1 / (q : ℚ) = ((q : ℚ) + 1) / q := by field_simp
      rw [e, div_mul_div_comm, div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) hD]
      linarith
    · have hlt_cut : p + 1 ≤ r.cut := by omega
      have h2dvd : 2 ∣ p + 1 := by
        rcases hp.eq_two_or_odd with h2 | hodd
        · exact absurd h2 (hR p hpR).2.1
        · omega
      have hcop : Nat.Coprime 2 q := (Nat.coprime_primes Nat.prime_two hq).mpr hq2.symm
      have h2qd : 2 * q ∣ p + 1 := hcop.mul_dvd_of_dvd_of_dvd h2dvd hd
      obtain ⟨k, hk⟩ := h2qd
      have hk1 : 1 ≤ k := by
        by_contra h0
        have hk0 : k = 0 := by omega
        rw [hk0, mul_zero] at hk
        omega
      have hkm : k - 1 < r.cut / (2 * r.q) := by
        rw [hrq]
        have hle_div : k ≤ r.cut / (2 * q) := (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)
        omega
      have hj_eq : q * (2 * (k - 1 + 1)) = p + 1 := by
        have hk' : k - 1 + 1 = k := by omega
        rw [hk', hk]; ring
      have hj_pos : 2 * (k - 1 + 1) ≠ 0 := by omega
      have hv3 : q50 7 (2 * (k - 1 + 1)) = (p + 1).factorization 3 := by
        have hfac_eq : (p + 1).factorization 3 = (2 * (k - 1 + 1)).factorization 3 := by
          rw [← hj_eq, Nat.factorization_mul hq.ne_zero hj_pos, Finsupp.add_apply,
            hq.factorization, Finsupp.single_apply, if_neg hq3, zero_add]
        rw [hfac_eq]
        exact q59 7 _ hj_pos (by omega)
      have hkeep : q54 skipChk r.q (2 * (k - 1 + 1)) = true := by
        rw [hrq]
        exact q49 hR h19 hskipChk hmem_dvd hnsq hmin hpR hqR hj_eq.symm
      unfold q19 at hchk
      simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at hchk
      have hstep_all := hchk.2 (k - 1) hkm
      simp only [hkeep, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep_all
      unfold q62 at hstep_all
      simp only [List.all_eq_true, List.mem_range] at hstep_all
      have hp_eq : r.q * (2 * (k - 1 + 1)) - 1 = p := by rw [hrq, hj_eq]; omega
      have hcp_lt : c < 8 - q50 7 (2 * (k - 1 + 1)) := by omega
      have hpair := hstep_all c hcp_lt
      rw [hp_eq, hv3, hrq] at hpair
      unfold q45 at hpair
      have hβp : β skip p c = match q5 p with
          | some rp => (rp.w.get c : ℚ) / (q82 : ℚ)
          | none => ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
        unfold β
        rw [q11 hq hq2 hq3 hd]
      rw [hβp]
      cases hlp : q5 p with
      | some rp =>
        simp only [hlp, decide_eq_true_eq] at hpair ⊢
        have hpair' : (((q + 1) * rp.w.get c : ℕ) : ℚ) ≤
            ((q * r.w.get ((p + 1).factorization 3 + c) : ℕ) : ℚ) := by exact_mod_cast hpair
        push_cast at hpair'
        have e : (1 : ℚ) + 1 / (q : ℚ) = ((q : ℚ) + 1) / q := by field_simp
        rw [e, div_mul_div_comm, div_le_div_iff₀ (mul_pos (by linarith) hD) hD]
        nlinarith
      | none =>
        simp only [hlp, decide_eq_true_eq] at hpair ⊢
        have hpair' : (((q + 1) * (p + 1) * q82 : ℕ) : ℚ) ≤
            ((q * (p - 1) * r.w.get ((p + 1).factorization 3 + c) : ℕ) : ℚ) := by
          exact_mod_cast hpair
        have hp2 : (2 : ℚ) ≤ p := by exact_mod_cast hp.two_le
        have hsub : ((p - 1 : ℕ) : ℚ) = (p : ℚ) - 1 := Nat.cast_sub (by have := hp.two_le; omega)
        push_cast at hpair'
        rw [hsub] at hpair'
        have e : (1 : ℚ) + 1 / (q : ℚ) = ((q : ℚ) + 1) / q := by field_simp
        rw [e, div_mul_div_comm, div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) hD]
        linarith

-- ============================================================
-- Knapsack DP soundness
-- ============================================================

private lemma q21 (dp w : q67) (e c : ℕ) :
    ∀ d, dp.get c ≤ q1 dp w e c d
  | 0 => by
    unfold q1
    split_ifs
    · exact le_max_left _ _
    · exact le_refl _
  | d + 1 => by
    unfold q1
    split_ifs
    · exact (q21 dp w e c d).trans (le_max_left _ _)
    · exact q21 dp w e c d

private lemma q8 (dp w : q67) (e c : ℕ) :
    ∀ d d', d' ≤ d → e + d' ≤ c →
      q12 (dp.get (c - e - d')) (w.get d') ≤ q1 dp w e c d
  | 0, d', hd', hec => by
    have hd0 : d' = 0 := by omega
    subst hd0
    unfold q1
    have hec' : e ≤ c := by omega
    simp only [hec', ↓reduceIte, Nat.sub_zero]
    exact le_max_right _ _
  | d + 1, d', hd', hec => by
    unfold q1
    by_cases hEq : d' = d + 1
    · subst hEq
      simp only [hec, ↓reduceIte]
      exact le_max_right _ _
    · have hle : d' ≤ d := by omega
      have ih := q8 dp w e c d d' hle hec
      split_ifs
      · exact ih.trans (le_max_left _ _)
      · exact ih

private lemma q70 (skip : ℕ) (item : ℕ × ℕ) (dp : q67) (c : ℕ) (hc : c ≤ 7) :
    dp.get c ≤ (q26 skip item dp).get c := by
  unfold q26
  interval_cases c <;> exact q21 dp _ item.2 _ _

private lemma q66 (skip : ℕ) (item : ℕ × ℕ) (dp : q67) (c d' : ℕ)
    (hc : c ≤ 7) (hed : item.2 + d' ≤ c) :
    q12 (dp.get (c - item.2 - d')) ((q10 skip item.1).get d') ≤
      (q26 skip item dp).get c := by
  unfold q26
  interval_cases c <;> exact q8 dp _ item.2 _ _ d' (by omega) hed

private theorem q35 (skip : ℕ) (e d : ℕ → ℕ) :
    ∀ (items : List (ℕ × ℕ)) (K : Finset ℕ) (c : ℕ),
      (∀ it ∈ items, it.2 = e it.1) →
      (∀ q ∈ K, q ∈ items.map Prod.fst) →
      ∑ q ∈ K, (e q + d q) ≤ c →
      c ≤ 7 →
      ∏ q ∈ K, ((q10 skip q).get (d q) : ℚ) / (q82 : ℚ) ≤
        ((q16 skip items).get c : ℚ) / (q82 : ℚ)
  | [], K, c, _, hK, _, hc => by
    have hKe : K = ∅ := by
      ext q
      simp only [Finset.notMem_empty, iff_false]
      intro hq
      have := hK q hq
      simp at this
    subst hKe
    have hD : (0 : ℚ) < q82 := by norm_num [q82]
    have hget : (q16 skip []).get c = q82 := by
      unfold q16
      interval_cases c <;> rfl
    rw [Finset.prod_empty, hget, div_self hD.ne']
  | it :: rest, K, c, he, hK, hcost, hc => by
    have he_rest : ∀ x ∈ rest, x.2 = e x.1 := fun x hx => he x (List.mem_cons_of_mem _ hx)
    by_cases hmem : it.1 ∈ K
    · have her : it.2 = e it.1 := he it List.mem_cons_self
      let K' := K.erase it.1
      have hK' : ∀ q ∈ K', q ∈ rest.map Prod.fst := fun q hq => by
        have hne : q ≠ it.1 := Finset.ne_of_mem_erase hq
        have hm := hK q (Finset.mem_of_mem_erase hq)
        simp only [List.map_cons, List.mem_cons] at hm
        exact hm.resolve_left hne
      have hsplit_sum : (e it.1 + d it.1) + ∑ q ∈ K', (e q + d q) = ∑ q ∈ K, (e q + d q) :=
        Finset.add_sum_erase K (fun q => e q + d q) hmem
      have hed : it.2 + d it.1 ≤ c := by omega
      have hcost' : ∑ q ∈ K', (e q + d q) ≤ c - it.2 - d it.1 := by omega
      have ih := q35 skip e d rest K' (c - it.2 - d it.1) he_rest hK' hcost' (by omega)
      have hw0 : (0 : ℚ) ≤ ((q10 skip it.1).get (d it.1) : ℚ) / (q82 : ℚ) := by positivity
      have hstep := q66 skip it (q16 skip rest) c (d it.1) hc hed
      have hstepq : (q12 ((q16 skip rest).get (c - it.2 - d it.1))
          ((q10 skip it.1).get (d it.1)) : ℚ) / (q82 : ℚ) ≤
          ((q16 skip (it :: rest)).get c : ℚ) / (q82 : ℚ) := by
        change _ ≤ ((q26 skip it (q16 skip rest)).get c : ℚ) / (q82 : ℚ)
        exact div_le_div_of_nonneg_right (by exact_mod_cast hstep) (by norm_num [q82])
      rw [← Finset.mul_prod_erase K _ hmem, mul_comm]
      exact ((mul_le_mul_of_nonneg_right ih hw0).trans (q20 _ _)).trans hstepq
    · have hK' : ∀ q ∈ K, q ∈ rest.map Prod.fst := fun q hq => by
        have hne : q ≠ it.1 := fun h => hmem (h ▸ hq)
        have hm := hK q hq
        simp only [List.map_cons, List.mem_cons] at hm
        exact hm.resolve_left hne
      have ih := q35 skip e d rest K c he_rest hK' hcost hc
      have hge := q70 skip it (q16 skip rest) c hc
      have hgeq : ((q16 skip rest).get c : ℚ) / (q82 : ℚ) ≤
          ((q16 skip (it :: rest)).get c : ℚ) / (q82 : ℚ) := by
        change _ ≤ ((q26 skip it (q16 skip rest)).get c : ℚ) / (q82 : ℚ)
        exact div_le_div_of_nonneg_right (by exact_mod_cast hge) (by norm_num [q82])
      exact ih.trans hgeq

-- ============================================================
-- Mersenne and 3-root classification and tail bounds
-- ============================================================

private lemma q36 {q k : ℕ} (hq : q.Prime) (hk : q + 1 = 2 ^ k)
    (hlt : q < 131071) : q = 3 ∨ q = 7 ∨ q = 31 ∨ q = 127 ∨ q = 8191 := by
  have hk17 : k < 17 := by
    by_contra h
    have : 2 ^ 17 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  interval_cases k <;> simp at hk <;> subst hk <;> first | omega | (norm_num at hq)

private lemma q43 (skip : ℕ) (d : ℕ → ℕ) (Mbig : Finset ℕ)
    (hMp : ∀ q ∈ Mbig, q.Prime ∧ 8191 ≤ q ∧ ∃ k, q + 1 = 2 ^ k) :
    ∏ q ∈ Mbig, β skip q (d q) ≤ (q44 : ℚ) / (q82 : ℚ) := by
  have hβ0 : ∀ q ∈ Mbig, 0 ≤ β skip q (d q) := fun q hq => by
    have := (q27 (skip := skip) (hMp q hq).1.two_le (d q)).1
    have h0 : (0 : ℚ) ≤ 1 / (q : ℚ) := by positivity
    linarith
  have hleB : ∏ q ∈ Mbig, β skip q (d q) ≤ ∏ q ∈ Mbig, (((q : ℚ) + 1) / ((q : ℚ) - 1)) :=
    Finset.prod_le_prod hβ0 fun q hq => (q27 (hMp q hq).1.two_le (d q)).2
  let Mrest := Mbig.erase 8191
  have hrest_ge : ∀ q ∈ Mrest, 131071 ≤ q := fun q hq => by
    have hqM := Finset.mem_of_mem_erase hq
    have hne := Finset.ne_of_mem_erase hq
    obtain ⟨hp, hge, k, hk⟩ := hMp q hqM
    by_contra hlt
    have hsm := q36 hp hk (by omega)
    omega
  have hrest_dbl : ∀ q ∈ Mrest, ∀ q' ∈ Mrest, q < q' → 2 * q + 1 ≤ q' := fun q hq q' hq' hlt => by
    obtain ⟨_, _, k, hk⟩ := hMp q (Finset.mem_of_mem_erase hq)
    obtain ⟨_, _, k', hk'⟩ := hMp q' (Finset.mem_of_mem_erase hq')
    have hkk : k < k' := by
      by_contra hcon
      have : 2 ^ k' ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have : 2 ^ (k + 1) ≤ 2 ^ k' := Nat.pow_le_pow_right (by decide) (by omega)
    rw [pow_succ] at this
    omega
  have htb : ∏ q ∈ Mrest, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ (131071 + 1) / (131071 - 3) :=
    tail_bound Mrest.card Mrest 131071 rfl (by decide) hrest_ge hrest_dbl
  refine hleB.trans ?_
  by_cases h8 : 8191 ∈ Mbig
  · rw [← Finset.mul_prod_erase Mbig _ h8]
    have h8pos : (0 : ℚ) ≤ (((8191 : ℕ) : ℚ) + 1) / (((8191 : ℕ) : ℚ) - 1) := by norm_num
    refine (mul_le_mul_of_nonneg_left htb h8pos).trans ?_
    norm_num [q44, q82]
  · have hEq : Mrest = Mbig := Finset.erase_eq_of_notMem h8
    rw [← hEq]
    refine htb.trans ?_
    norm_num [q44, q82]

private lemma q72 {q : ℕ}
    (hp : q.Prime) (hq2 : q ≠ 2) (hq3 : q ≠ 3)
    (hforb : q ∉ ({7,17,67,83,331,661} : Finset ℕ)) (h19 : q ≠ 19)
    (h3d : 3 ∣ q + 1) (hle : q ≤ 5000)
    (hodd : ∀ c, c.Prime → c ≠ 2 → c ∣ q + 1 → c = 3) :
    q ∈ q42 := by
  obtain ⟨k, j, hkj⟩ := two_pow_mul_pow_of_odd_primes_eq (show q + 1 ≠ 0 by omega) hodd
  have h2d : 2 ∣ q + 1 := by
    rcases hp.eq_two_or_odd with h2 | hodd_q
    · exact absurd h2 hq2
    · omega
  have hk1 : 1 ≤ k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    rw [hk0, pow_zero, one_mul] at hkj
    have h23 : 2 ∣ 3 := Nat.prime_two.dvd_of_dvd_pow (hkj ▸ h2d)
    norm_num at h23
  have hj1 : 1 ≤ j := by
    by_contra h0
    have hj0 : j = 0 := by omega
    rw [hj0, pow_zero, mul_one] at hkj
    have h32 : 3 ∣ 2 := Nat.prime_three.dvd_of_dvd_pow (hkj ▸ h3d)
    norm_num at h32
  have hk11 : k < 11 := by
    by_contra hge
    have h2k : 2 ^ 11 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    have h3j : 3 ≤ 3 ^ j := by
      simpa using Nat.pow_le_pow_right (show 0 < 3 by decide) hj1
    have : 2 ^ 11 * 3 ≤ 2 ^ k * 3 ^ j := Nat.mul_le_mul h2k h3j
    omega
  have hj8 : j < 8 := by
    by_contra hge
    have h3j : 3 ^ 8 ≤ 3 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
    have h2k : 2 ≤ 2 ^ k := by
      simpa using Nat.pow_le_pow_right (show 0 < 2 by decide) hk1
    have : 2 * 3 ^ 8 ≤ 2 ^ k * 3 ^ j := Nat.mul_le_mul h2k h3j
    omega
  have hq_eq : 2 ^ k * 3 ^ j - 1 = q := by omega
  have hforb' : q ∉ q2 := by
    intro h
    simp [q2] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hforb (by decide)
    · exact hforb (by decide)
    · exact h19 rfl
    · exact hforb (by decide)
    · exact hforb (by decide)
    · exact hforb (by decide)
    · exact hforb (by decide)
  have hres := q69 ⟨k, hk11⟩ ⟨j, hj8⟩ hk1 hj1
  dsimp only at hres
  rw [hq_eq] at hres
  exact hres hle (q13 hp) hq2 hq3 hforb'

-- ============================================================
-- Main contradiction when 19 ∉ R and skip ∉ R
-- ============================================================

theorem contradiction_of_absent {b : ℕ} {R : Finset ℕ} {skip : ℕ}
    (hR : ∀ p ∈ R, p.Prime ∧ p ≠ 2 ∧ p ≠ 3 ∧ p ∉ ({7,17,67,83,331,661} : Finset ℕ))
    (hdvd : (∏ p ∈ R, (p + 1)) ∣ 2 ^ b * 2187 * ∏ p ∈ R, p)
    (hab : 1601 * ∏ p ∈ R, p ≤ 1000 * ∏ p ∈ R, (p + 1))
    (h19 : 19 ∉ R) (hskip_mem : skip ∈ targetPrimes) (hskip_not : skip ∉ R) : False := by
  classical
  obtain ⟨hsp, hs2, hs3⟩ := q57 skip hskip_mem
  have hskip : skip.Prime ∧ skip ≠ 2 ∧ skip ≠ 3 ∧ skip ∉ R := ⟨hsp, hs2, hs3, hskip_not⟩
  obtain ⟨hbudget, hfacq⟩ := q73 hR hdvd
  have hmem_dvd : ∀ q, q.Prime → q ≠ 2 → q ≠ 3 → ∀ p ∈ R, q ∣ p + 1 → q ∈ R := by
    intro q hq hq2 hq3 p hp hqd
    have h1 : 1 ≤ (p + 1).factorization q := hq.factorization_pos_of_dvd (show p + 1 ≠ 0 by omega) hqd
    have h2 : (p + 1).factorization q ≤ ∑ x ∈ R, (x + 1).factorization q :=
      Finset.single_le_sum (f := fun x => (x + 1).factorization q) (fun _ _ => Nat.zero_le _) hp
    have h3 := hfacq q hq hq2 hq3
    by_contra hnot
    rw [if_neg hnot] at h3
    omega
  have hnsq : ∀ q, q.Prime → q ≠ 2 → q ≠ 3 → ∀ p ∈ R, ¬ q * q ∣ p + 1 := by
    intro q hq hq2 hq3 p hp hsq
    have hpow : q ^ 2 ∣ p + 1 := by simpa [sq] using hsq
    have h2 : 2 ≤ (p + 1).factorization q := (hq.pow_dvd_iff_le_factorization (show p + 1 ≠ 0 by omega)).mp hpow
    have hle : (p + 1).factorization q ≤ ∑ x ∈ R, (x + 1).factorization q :=
      Finset.single_le_sum (f := fun x => (x + 1).factorization q) (fun _ _ => Nat.zero_le _) hp
    have h3 := hfacq q hq hq2 hq3
    split_ifs at h3 <;> omega
  have huniq : ∀ q, q.Prime → q ≠ 2 → q ≠ 3 → ∀ p ∈ R, ∀ p' ∈ R, q ∣ p + 1 → q ∣ p' + 1 → p = p' := by
    intro q hq hq2 hq3 p hp p' hp' hd1 hd2
    by_contra hne
    have h1 : 1 ≤ (p + 1).factorization q := hq.factorization_pos_of_dvd (Nat.succ_ne_zero p) hd1
    have h2 : 1 ≤ (p' + 1).factorization q := hq.factorization_pos_of_dvd (Nat.succ_ne_zero p') hd2
    have hsub : ({p, p'} : Finset ℕ) ⊆ R := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hp
      · exact (Finset.mem_singleton.mp hx) ▸ hp'
    have hsum2 : (p + 1).factorization q + (p' + 1).factorization q ≤ ∑ x ∈ R, (x + 1).factorization q := by
      have hs := Finset.sum_le_sum_of_subset_of_nonneg (f := fun x => (x + 1).factorization q) hsub (fun _ _ _ => Nat.zero_le _)
      rwa [Finset.sum_pair hne] at hs
    have h3 := hfacq q hq hq2 hq3
    split_ifs at h3 <;> omega
  -- Convert abundance inequality to ℚ
  have habQ : (1601 : ℚ) / 1000 ≤ ∏ p ∈ R, (1 + 1 / (p : ℚ)) := by
    have hY : (0 : ℚ) < ∏ p ∈ R, (p : ℚ) :=
      Finset.prod_pos fun p hp => by exact_mod_cast (hR p hp).1.pos
    have hcast : (1601 : ℚ) * ∏ p ∈ R, (p : ℚ) ≤ 1000 * ∏ p ∈ R, ((p : ℚ) + 1) := by
      have h := (Nat.cast_le (α := ℚ)).mpr hab
      push_cast at h
      exact h
    have e : ∏ p ∈ R, (1 + 1 / (p : ℚ)) = (∏ p ∈ R, ((p : ℚ) + 1)) / ∏ p ∈ R, (p : ℚ) := by
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun p hp => ?_
      have : (0 : ℚ) < p := by exact_mod_cast (hR p hp).1.pos
      field_simp
    rw [e, div_le_div_iff₀ (by norm_num) hY]
    linarith
  -- Construct parent map g and apply q48
  obtain ⟨g, hg⟩ := exists_child ({3} : Finset ℕ)
  have hg1 : ∀ p ∈ R, g p ∈ R → g p ≠ 1 := fun p _ h h1 => by
    have := (hR _ h).1
    rw [h1] at this
    exact Nat.not_prime_one this
  have hg_props : ∀ p ∈ R, g p ∈ R → (g p).Prime ∧ g p ≠ 2 ∧ g p ≠ 3 := fun p hp h => by
    have hgp := (hg p).2.2.1 (hg1 p hp h)
    exact ⟨hgp.1, hgp.2.1, fun h3 => hgp.2.2 (by simp [h3])⟩
  have hmin_g : ∀ p ∈ R, g p ∈ R → ∀ r, r.Prime → r ≠ 2 → r ≠ 3 → r ∣ p + 1 → g p ≤ r := by
    intro p _ _ r hr hr2 hr3 hrd
    exact (hg p).2.2.2 r hr hr2 (by simp [hr3]) hrd
  obtain ⟨d, hdsum, hdprod⟩ := q48 g (fun p => (p + 1).factorization 3) (β skip) 7
    R.card R rfl
    (fun p hp => (hR p hp).1.pos)
    (fun p hp h => by
      obtain ⟨hgp, hg2, _⟩ := hg_props p hp h
      have := two_mul_le hgp hg2 (hR p hp).1 (hR p hp).2.1 (hg p).1
      have := hgp.two_le
      omega)
    (fun p hp p' hp' h he => by
      obtain ⟨hgp, hg2, hg3⟩ := hg_props p hp h
      exact huniq (g p) hgp hg2 hg3 p hp p' hp' (hg p).1 (he ▸ (hg p').1))
    hbudget
    (fun p hp c => (q27 (hR p hp).1.two_le c).1)
    (fun p hp h c hc => q74 hR h19 hskip
      (fun r hr hr2 hr3 hrd => hmem_dvd r hr hr2 hr3 p hp hrd)
      (fun r hr hr2 hr3 => hnsq r hr hr2 hr3 p hp)
      (hmin_g p hp h) hp h (hg p).1 hc)
  let L := R.filter (fun q => g q ∉ R)
  have hsubL : L ⊆ R := Finset.filter_subset _ _
  have hLroot : ∀ q ∈ L, ∀ c, c.Prime → c ≠ 2 → c ∣ q + 1 → c = 3 := fun q hq c hc hc2 hcd => by
    obtain ⟨hqR, hgq⟩ := Finset.mem_filter.mp hq
    by_cases h1 : g q = 1
    · exact Finset.mem_singleton.mp ((hg q).2.1 h1 c hc hc2 hcd)
    · have hgp := (hg q).2.2.1 h1
      have hne3 : g q ≠ 3 := fun h3 => hgp.2.2 (by simp [h3])
      exact absurd (hmem_dvd (g q) hgp.1 hgp.2.1 hne3 q hqR (hg q).1) hgq
  -- Partition L into Msmall, Mbig, Tsmall, Tbig
  let M := L.filter (fun q => ¬ 3 ∣ q + 1)
  let T := L.filter (fun q => 3 ∣ q + 1)
  let Msmall := M.filter (fun q => q < 8191)
  let Mbig := M.filter (fun q => ¬ q < 8191)
  let Tsmall := T.filter (fun q => q ≤ 5000)
  let Tbig := T.filter (fun q => ¬ q ≤ 5000)
  let K := Msmall ∪ Tsmall
  have hdisj_MT : Disjoint M T := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h1 h2
  have hdisj_Msmall_Tsmall : Disjoint Msmall Tsmall :=
    hdisj_MT.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hdisj_K_Tbig : Disjoint K Tbig := by
    refine Finset.disjoint_union_left.mpr ⟨?_, ?_⟩
    · exact hdisj_MT.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    · exact Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
  have hsubK : K ⊆ L := Finset.union_subset
    ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
    ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
  have hsubTbig : Tbig ⊆ L := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have hprodL : ∏ q ∈ L, β skip q (d q) =
      (∏ q ∈ K, β skip q (d q)) * (∏ q ∈ Tbig, β skip q (d q)) * (∏ q ∈ Mbig, β skip q (d q)) := by
    have h1 : (∏ q ∈ T, β skip q (d q)) * (∏ q ∈ M, β skip q (d q)) = ∏ q ∈ L, β skip q (d q) :=
      Finset.prod_filter_mul_prod_filter_not L (fun q => 3 ∣ q + 1) (fun q => β skip q (d q))
    have h2 : (∏ q ∈ Msmall, β skip q (d q)) * (∏ q ∈ Mbig, β skip q (d q)) = ∏ q ∈ M, β skip q (d q) :=
      Finset.prod_filter_mul_prod_filter_not M (fun q => q < 8191) (fun q => β skip q (d q))
    have h3 : (∏ q ∈ Tsmall, β skip q (d q)) * (∏ q ∈ Tbig, β skip q (d q)) = ∏ q ∈ T, β skip q (d q) :=
      Finset.prod_filter_mul_prod_filter_not T (fun q => q ≤ 5000) (fun q => β skip q (d q))
    have h4 : ∏ q ∈ K, β skip q (d q) = (∏ q ∈ Msmall, β skip q (d q)) * (∏ q ∈ Tsmall, β skip q (d q)) :=
      Finset.prod_union hdisj_Msmall_Tsmall
    rw [← h1, ← h2, ← h3, h4]
    ring
  -- Budget split between K and Tbig
  let cK := ∑ q ∈ K, ((q + 1).factorization 3 + d q)
  have hdsumL : ∑ q ∈ L, ((q + 1).factorization 3 + d q) = ∑ p ∈ R, (p + 1).factorization 3 := hdsum
  have hsum_KTbig : cK + ∑ q ∈ Tbig, ((q + 1).factorization 3 + d q) ≤ 7 := by
    have h1 : ∑ q ∈ K ∪ Tbig, ((q + 1).factorization 3 + d q) ≤ ∑ q ∈ L, ((q + 1).factorization 3 + d q) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.union_subset hsubK hsubTbig) (fun _ _ _ => Nat.zero_le _)
    rw [Finset.sum_union hdisj_K_Tbig] at h1
    omega
  have hcK7 : cK ≤ 7 := by omega
  have hTbig_card : Tbig.card ≤ 7 - cK := by
    have h1 : Tbig.card ≤ ∑ q ∈ Tbig, ((q + 1).factorization 3 + d q) := by
      simpa using Finset.sum_le_sum (s := Tbig) (f := fun _ => 1)
        (g := fun q => (q + 1).factorization 3 + d q) fun q hq => by
        have h3d : 3 ∣ q + 1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2
        have hpos := Nat.prime_three.factorization_pos_of_dvd (show q + 1 ≠ 0 by omega) h3d
        omega
    omega
  -- Bound 1: K via q35
  have hβ0_L : ∀ q ∈ L, 0 ≤ β skip q (d q) := fun q hq => by
    have := (q27 (skip := skip) (hR q (hsubL hq)).1.two_le (d q)).1
    have h0 : (0 : ℚ) ≤ 1 / (q : ℚ) := by positivity
    linarith
  have he_items : ∀ it ∈ q24 skip, it.2 = (it.1 + 1).factorization 3 := fun it hit => by
    have hmem := (List.mem_filter.mp hit).1
    obtain ⟨hv3, hnd⟩ := q53 it hmem
    have hle7 : (it.1 + 1).factorization 3 ≤ 7 := by
      by_contra hgt
      have h8 : 8 ≤ (it.1 + 1).factorization 3 := by omega
      exact hnd ((Nat.prime_three.pow_dvd_iff_le_factorization (Nat.succ_ne_zero it.1)).mpr h8)
    rw [hv3, q59 7 (it.1 + 1) (Nat.succ_ne_zero it.1) hle7]
  have hK_in_items : ∀ q ∈ K, q ∈ (q24 skip).map Prod.fst := fun q hq => by
    have hqR : q ∈ R := hsubL (hsubK hq)
    have hq_ne_skip : q ≠ skip := fun h => hskip_not (h ▸ hqR)
    have hin_all : q ∈ q14.map Prod.fst := by
      rcases Finset.mem_union.mp hq with hM | hT
      · obtain ⟨hMq, hlt⟩ := Finset.mem_filter.mp hM
        obtain ⟨hLq, hnd3⟩ := Finset.mem_filter.mp hMq
        have hpow : ∃ k, q + 1 = 2 ^ k := two_pow_of_no_odd_prime fun c hc hc2 hcd =>
          hnd3 (hLroot q hLq c hc hc2 hcd ▸ hcd)
        obtain ⟨k, hk⟩ := hpow
        have hsm := mersenne_small (hR q hqR).1 hk hlt
        rcases hsm with rfl | rfl | rfl | rfl
        · exact absurd rfl (hR 3 hqR).2.2.1
        · exact absurd (by decide) (hR 7 hqR).2.2.2
        · decide
        · decide
      · obtain ⟨hTq, hle⟩ := Finset.mem_filter.mp hT
        obtain ⟨hLq, h3d⟩ := Finset.mem_filter.mp hTq
        have hq19 : q ≠ 19 := fun h => h19 (h ▸ hqR)
        have hsm3 := q72 (hR q hqR).1 (hR q hqR).2.1 (hR q hqR).2.2.1
          (hR q hqR).2.2.2 hq19 h3d hle (hLroot q hLq)
        exact q58 q hsm3
    obtain ⟨it, hit_mem, rfl⟩ := List.mem_map.mp hin_all
    refine List.mem_map.mpr ⟨it, List.mem_filter.mpr ⟨hit_mem, ?_⟩, rfl⟩
    simp [hq_ne_skip]
  have hK_bound : ∏ q ∈ K, β skip q (d q) ≤ ((q16 skip (q24 skip)).get cK : ℚ) / (q82 : ℚ) := by
    have hstep1 : ∏ q ∈ K, β skip q (d q) ≤ ∏ q ∈ K, ((q10 skip q).get (d q) : ℚ) / (q82 : ℚ) :=
      Finset.prod_le_prod (fun q hq => hβ0_L q (hsubK hq))
        (fun q hq => q61 skip q (d q) (hR q (hsubL (hsubK hq))).1.two_le)
    exact hstep1.trans (q35 skip (fun p => (p + 1).factorization 3) d (q24 skip) K cK
      he_items hK_in_items (le_refl cK) hcK7)
  -- Bound 2: Tbig via q40
  have hTbig_bound : ∏ q ∈ Tbig, β skip q (d q) ≤ (q40 q9 (7 - cK) : ℚ) / (q82 : ℚ) := by
    have h1 : ∀ q ∈ Tbig, β skip q (d q) ≤ (q9 : ℚ) / (q82 : ℚ) := fun q hq => by
      have hgt : 5001 ≤ q := by
        have := (Finset.mem_filter.mp hq).2
        omega
      have hqR := hsubL (hsubTbig hq)
      have hB := (q27 (skip := skip) (hR q hqR).1.two_le (d q)).2.trans (B_anti (by decide : 2 ≤ 5001) hgt)
      refine hB.trans ?_
      norm_num [q9, q82]
    have h2 : ∏ q ∈ Tbig, β skip q (d q) ≤ ((q9 : ℚ) / (q82 : ℚ)) ^ Tbig.card := by
      simpa only [Finset.prod_const] using Finset.prod_le_prod (fun q hq => hβ0_L q (hsubTbig hq)) h1
    have h3 : ((q9 : ℚ) / (q82 : ℚ)) ^ Tbig.card ≤ ((q9 : ℚ) / (q82 : ℚ)) ^ (7 - cK) :=
      pow_le_pow_right₀ (by norm_num [q9, q82]) hTbig_card
    exact (h2.trans h3).trans (q51 q9 (7 - cK))
  -- Bound 3: Mbig via q43
  have hMbig_bound : ∏ q ∈ Mbig, β skip q (d q) ≤ (q44 : ℚ) / (q82 : ℚ) := by
    apply q43 skip d Mbig
    intro q hq
    obtain ⟨hMq, hge⟩ := Finset.mem_filter.mp hq
    obtain ⟨hLq, hnd3⟩ := Finset.mem_filter.mp hMq
    refine ⟨(hR q (hsubL hLq)).1, by omega, ?_⟩
    exact two_pow_of_no_odd_prime fun c hc hc2 hcd => hnd3 (hLroot q hLq c hc hc2 hcd ▸ hcd)
  -- Combine the 3 bounds
  have hK0 : 0 ≤ ∏ q ∈ K, β skip q (d q) := Finset.prod_nonneg fun q hq => hβ0_L q (hsubK hq)
  have hTbig0 : 0 ≤ ∏ q ∈ Tbig, β skip q (d q) := Finset.prod_nonneg fun q hq => hβ0_L q (hsubTbig hq)
  have hMbig0 : 0 ≤ ∏ q ∈ Mbig, β skip q (d q) := Finset.prod_nonneg fun q hq =>
    hβ0_L q ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _) hq)
  have hKT_bound : (∏ q ∈ K, β skip q (d q)) * (∏ q ∈ Tbig, β skip q (d q)) ≤
      (q12 ((q16 skip (q24 skip)).get cK) (q40 q9 (7 - cK)) : ℚ) / (q82 : ℚ) :=
    (mul_le_mul hK_bound hTbig_bound hTbig0 (hK0.trans hK_bound)).trans (q20 _ _)
  have hL_bound : ∏ q ∈ L, β skip q (d q) ≤ (q47 skip cK : ℚ) / (q82 : ℚ) := by
    rw [hprodL]
    exact (mul_le_mul hKT_bound hMbig_bound hMbig0 ((mul_nonneg hK0 hTbig0).trans hKT_bound)).trans
      (q20 _ _)
  -- Final strict inequality from q52
  have hfinal_lt : 1000 * q47 skip cK < 1601 * q82 := by
    have hval := q52
    unfold q30 at hval
    simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at hval
    exact hval skip hskip_mem cK (by omega)
  have hfinalQ : (q47 skip cK : ℚ) / (q82 : ℚ) < 1601 / 1000 := by
    have hD : (0 : ℚ) < q82 := by norm_num [q82]
    have hq : ((1000 * q47 skip cK : ℕ) : ℚ) < ((1601 * q82 : ℕ) : ℚ) := by exact_mod_cast hfinal_lt
    push_cast at hq
    rw [div_lt_div_iff₀ hD (by norm_num)]
    linarith
  have hchain : (1601 : ℚ) / 1000 ≤ (q47 skip cK : ℚ) / (q82 : ℚ) :=
    (habQ.trans hdprod).trans hL_bound
  linarith

end OMA.E1052Forest12

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H3_R3.H1 := by
  intro b R hR hdvd hab
  by_cases h19 : 19 ∈ R
  · exact Or.inl h19
  · right
    intro s hs
    by_contra hns
    have hs' : s ∈ OMA.E1052Forest12.targetPrimes := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      simp only [OMA.E1052Forest12.targetPrimes, List.mem_cons, List.not_mem_nil, or_false]
      exact hs
    exact OMA.E1052Forest12.contradiction_of_absent hR hdvd hab h19 hs' hns
