import OMAReductions.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1

/-!
# A249609 第 20 列对同余类 q % 1890 = 41 的归约

对 q % 1890 = 41（即 a = 3240*q + 2705 满足 a % 6123600 = 135545），
第 20 列的周期为 30618000 = 5 * 6123600。
在其 5 个提升中，第 20 列消除了其中 4 个（t = 1, 2, 3, 4），
仅保留 q % 9450 = 41（按模 18900 拆分为 q % 18900 = 41 与 q % 18900 = 9491 两个子问题）。
为避免内核构造超大幂次 2^r 及重复平方，本文件采用预计算折叠基数表的分块长除法与快速模幂在内核中直接验证。
-/

namespace OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1
open OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1

/-- 二进制表示中 1 的个数（汉明重量）。 -/
private def wt (n : ℕ) := (Nat.digits 2 n).count 1

/-- 汉明重量的二进制低位拆分引理。 -/
private lemma half (n : ℕ) : wt n = wt (n / 2) + n % 2 := by
  have h := count_ones_append (n / 2) 1 (n % 2) (by simpa using Nat.mod_lt n (by decide : 0 < 2))
  rw [pow_one, Nat.div_add_mod'] at h
  change wt n = wt (n / 2) + wt (n % 2) at h
  rw [h]
  rcases (show n % 2 = 0 ∨ n % 2 = 1 by omega) with e | e <;> rw [e] <;> rfl

/-- 按位异或保持汉明重量奇偶性之和。 -/
private lemma xorParity (a b : ℕ) : wt (a ^^^ b) % 2 = (wt a + wt b) % 2 := by
  induction h : a + b using Nat.strong_induction_on generalizing a b with
  | h n ih =>
    by_cases hn : n = 0
    · have ha : a = 0 := by omega
      have hb : b = 0 := by omega
      subst_vars; rfl
    have hh := ih (a / 2 + b / 2) (by omega) (a / 2) (b / 2) rfl
    have ha := half a
    have hb := half b
    have hab := half (a ^^^ b)
    rw [Nat.xor_div_two] at hab
    have hm := Nat.xor_mod_two_eq (m := a) (n := b)
    omega

/-- 使用预计算的 2 的幂基数表进行高低位异或折叠，避免重复平方。 -/
private def foldBs : List ℕ → ℕ → ℕ
  | [], n => wt n % 2
  | b :: bs, n => foldBs bs ((n / b) ^^^ (n % b))

private theorem foldBs_exact : ∀ (bs : List ℕ) (n : ℕ),
    (∀ b ∈ bs, ∃ k, b = 2 ^ k) → foldBs bs n = wt n % 2
  | [], _, _ => rfl
  | b :: bs, n, hpow => by
    simp only [foldBs]
    rw [foldBs_exact bs _ (fun x hx => hpow x (by simp [hx]))]
    obtain ⟨k, rfl⟩ := hpow b (by simp)
    rw [xorParity]
    have h := count_ones_append (n / 2 ^ k) k (n % 2 ^ k) (Nat.mod_lt _ (by positivity))
    rw [Nat.div_add_mod'] at h
    exact congrArg (· % 2) h.symm

/-- 一次性生成 [b, b^2, b^4, ...] 基数表。 -/
private def mkSqList : ℕ → ℕ → List ℕ
  | 0, _ => []
  | j + 1, b => b :: mkSqList j (b * b)

private theorem mkSqList_pow : ∀ (j k : ℕ),
    ∀ x ∈ mkSqList j (2 ^ k), ∃ m, x = 2 ^ m
  | 0, _, _, hx => by simp [mkSqList] at hx
  | j + 1, k, x, hx => by
    simp only [mkSqList, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact ⟨k, rfl⟩
    · rw [← pow_add] at hx
      exact mkSqList_pow j (k + k) x hx

/-- 快速模幂，避免内核直接计算 2^l。 -/
private def modPow (a : ℕ) : ℕ → ℕ → ℕ
  | 0, m => 1 % m
  | e + 1, m =>
    if (e + 1) % 2 = 0 then
      let h := modPow a ((e + 1) / 2) m
      (h * h) % m
    else
      (a * modPow a e m) % m
termination_by e _ => e

private theorem modPow_eq (a e m : ℕ) : modPow a e m = a ^ e % m := by
  induction e using Nat.strong_induction_on with
  | h e ih =>
    cases e with
    | zero => simp [modPow]
    | succ e =>
      unfold modPow
      split_ifs with he
      · rw [ih ((e + 1) / 2) (by omega), ← Nat.mul_mod, ← pow_add]
        congr 2; omega
      · rw [ih e (by omega), Nat.mul_mod_mod, ← pow_succ']

/-- 分块长除法单步：向当前状态 (n % d, wt (n / d) % 2) 推入长度为 k 的块 chunk。 -/
private def stepChunk (d : ℕ) (bs : List ℕ) (base chunk : ℕ) (st : ℕ × ℕ) : ℕ × ℕ :=
  let v := st.1 * base + chunk
  (v % d, (st.2 + foldBs bs (v / d)) % 2)

private theorem stepChunk_spec (d k chunk n : ℕ) (bs : List ℕ) (hd : 0 < d) (hc : chunk < 2 ^ k)
    (hbs : ∀ b ∈ bs, ∃ m, b = 2 ^ m) :
    stepChunk d bs (2 ^ k) chunk (n % d, wt (n / d) % 2) =
      ((n * 2 ^ k + chunk) % d, wt ((n * 2 ^ k + chunk) / d) % 2) := by
  simp only [stepChunk, foldBs_exact bs _ hbs]
  have h1 : (n % d * 2 ^ k + chunk) % d = (n * 2 ^ k + chunk) % d := by
    rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
  have hdiv : (n * 2 ^ k + chunk) / d = (n / d) * 2 ^ k + (n % d * 2 ^ k + chunk) / d := by
    have hsplit : n * 2 ^ k + chunk = d * (n / d * 2 ^ k) + (n % d * 2 ^ k + chunk) := by
      have := Nat.div_add_mod n d
      nlinarith
    rw [hsplit, Nat.mul_add_div hd]
  have hlt : (n % d * 2 ^ k + chunk) / d < 2 ^ k := by
    rw [Nat.div_lt_iff_lt_mul hd]
    have hmod : n % d + 1 ≤ d := Nat.mod_lt n hd
    nlinarith
  have hwt := count_ones_append (n / d) k ((n % d * 2 ^ k + chunk) / d) hlt
  change wt ((n / d) * 2 ^ k + (n % d * 2 ^ k + chunk) / d) =
    wt (n / d) + wt ((n % d * 2 ^ k + chunk) / d) at hwt
  rw [h1, hdiv, hwt]
  ext
  · rfl
  · omega

/-- 重复推入 m 个相同的块（base 与 chunk 预先传入，零重复构造）。 -/
private def pushBlocks (d : ℕ) (bs : List ℕ) (base chunk : ℕ) : ℕ → ℕ × ℕ → ℕ × ℕ
  | 0, st => st
  | m + 1, st => pushBlocks d bs base chunk m (stepChunk d bs base chunk st)

private theorem pushBlocks_spec (d k : ℕ) (bs : List ℕ) (b : Bool) (m n : ℕ) (hd : 0 < d)
    (hbs : ∀ x ∈ bs, ∃ j, x = 2 ^ j) :
    pushBlocks d bs (2 ^ k) (if b then 2 ^ k - 1 else 0) m (n % d, wt (n / d) % 2) =
      let e := m * k
      let val := n * 2 ^ e + if b then 2 ^ e - 1 else 0
      (val % d, wt (val / d) % 2) := by
  induction m generalizing n with
  | zero => simp [pushBlocks]
  | succ m ih =>
    simp only [pushBlocks]
    have hchunk : (if b then 2 ^ k - 1 else 0) < 2 ^ k := by
      cases b <;> simp
    rw [stepChunk_spec d k _ n bs hd hchunk hbs, ih]
    have hval : (n * 2 ^ k + if b then 2 ^ k - 1 else 0) * 2 ^ (m * k) +
        (if b then 2 ^ (m * k) - 1 else 0) =
        n * 2 ^ ((m + 1) * k) + if b then 2 ^ ((m + 1) * k) - 1 else 0 := by
      have hpow : 2 ^ ((m + 1) * k) = 2 ^ k * 2 ^ (m * k) := by
        rw [Nat.succ_mul, Nat.add_comm, pow_add]
      cases b
      · simp [hpow, mul_assoc]
      · simp only [↓reduceIte]
        have hpos1 : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by decide)
        have hpos2 : 1 ≤ 2 ^ (m * k) := Nat.one_le_pow _ _ (by decide)
        have hpos3 : 1 ≤ 2 ^ ((m + 1) * k) := Nat.one_le_pow _ _ (by decide)
        rw [hpow] at hpos3 ⊢
        zify [hpos1, hpos2, hpos3]
        ring
    simp only [hval]

/-- 向状态推入 e 个相同比特 s.1，再推入 62 位整数 s.2。 -/
private def pushWordStep (d e : ℕ) (bs : List ℕ) (base rbase : ℕ) (st : ℕ × ℕ)
    (s : Bool × ℕ) : ℕ × ℕ :=
  let chunk := if s.1 then base - 1 else 0
  let st1 := pushBlocks d bs base chunk (e / 524288) st
  let rchunk := if s.1 then rbase - 1 else 0
  let st2 := stepChunk d bs rbase rchunk st1
  stepChunk d bs 4611686018427387904 s.2 st2

private theorem pushWordStep_spec (d e n : ℕ) (bs : List ℕ) (s : Bool × ℕ) (hd : 0 < d)
    (hs : s.2 < 4611686018427387904) (hbs : ∀ x ∈ bs, ∃ j, x = 2 ^ j) :
    pushWordStep d e bs (2 ^ 524288) (2 ^ (e % 524288)) (n % d, wt (n / d) % 2) s =
      let val := (n * 2 ^ e + if s.1 then 2 ^ e - 1 else 0) * 4611686018427387904 + s.2
      (val % d, wt (val / d) % 2) := by
  simp only [pushWordStep]
  rw [pushBlocks_spec d 524288 bs s.1 (e / 524288) n hd hbs]
  have hrc : (if s.1 then 2 ^ (e % 524288) - 1 else 0) < 2 ^ (e % 524288) := by
    cases s.1 <;> simp
  rw [stepChunk_spec d (e % 524288) _ _ bs hd hrc hbs]
  have hB : (4611686018427387904 : ℕ) = 2 ^ 62 := by decide
  rw [hB] at hs ⊢
  rw [stepChunk_spec d 62 s.2 _ bs hd hs hbs]
  have heq : (n * 2 ^ (e / 524288 * 524288) + if s.1 then 2 ^ (e / 524288 * 524288) - 1 else 0) *
      2 ^ (e % 524288) + (if s.1 then 2 ^ (e % 524288) - 1 else 0) =
      n * 2 ^ e + if s.1 then 2 ^ e - 1 else 0 := by
    have hde : e / 524288 * 524288 + e % 524288 = e := by omega
    have hp : 2 ^ e = 2 ^ (e / 524288 * 524288) * 2 ^ (e % 524288) := by
      rw [← pow_add, hde]
    cases s.1
    · simp [hp, mul_assoc]
    · simp only [↓reduceIte]
      have h1 : 1 ≤ 2 ^ (e / 524288 * 524288) := Nat.one_le_pow _ _ (by decide)
      have h2 : 1 ≤ 2 ^ (e % 524288) := Nat.one_le_pow _ _ (by decide)
      have h3 : 1 ≤ 2 ^ e := Nat.one_le_pow _ _ (by decide)
      rw [hp] at h3 ⊢
      zify [h1, h2, h3]
      ring
  rw [heq]

/-- 第 20 列下降阶乘在基数 B = 2^62 下的借位非负展开字。 -/
private def word20 : List (Bool × ℕ) :=
  [(false, 0), (true, 4490040918018555904), (false, 431565146817638399),
   (true, 3943076288086234624), (false, 610116075740491775), (true, 4240301231082159904),
   (false, 161429736530118959), (true, 4559425115064875184), (false, 12953636989943895),
   (true, 4609182159671920354), (false, 381922055502194), (true, 4611639737779635994),
   (false, 4465226757380), (true, 4611685676174876004), (false, 20692933629),
   (true, 4611686017453446004), (false, 34916945), (true, 4611686018426467354),
   (false, 16814), (true, 4611686018427387714), (false, 0)]

set_option maxHeartbeats 4000000 in
private theorem falling20 (x B : ℕ) (hx : 0 < x) (hB : B = 4611686018427387904) :
    word20.foldr (fun s n => (n * x + (if s.1 then x - 1 else 0)) * B + s.2) 0 =
      (x * B).descFactorial 20 := by
  let low (n c : ℕ) := (n * x + 0) * B + c
  let high (n c : ℕ) := (n * x + (x - 1)) * B + c
  calc
    _ = (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low 0 0) 4611686018427387714) 16814) 4611686018426467354) 34916945) 4611686017453446004) 20692933629) 4611685676174876004) 4465226757380) 4611639737779635994) 381922055502194) 4609182159671920354) 12953636989943895) 4559425115064875184) 161429736530118959) 4240301231082159904) 610116075740491775) 3943076288086234624) 431565146817638399) 4490040918018555904) 0) := rfl
    _ = _ := by
      dsimp only [low, high]
      rw [hB]
      apply Int.ofNat_inj.mp
      norm_num [Nat.descFactorial]
      simp (disch := omega) only [Nat.cast_sub, Nat.cast_mul, Nat.cast_ofNat]
      ring

private theorem foldl_pushWordStep_spec (d e : ℕ) (bs : List ℕ) (hd : 0 < d)
    (hbs : ∀ x ∈ bs, ∃ j, x = 2 ^ j) :
    ∀ (ls : List (Bool × ℕ)) (n : ℕ), (∀ s ∈ ls, s.2 < 4611686018427387904) →
      ls.foldl (pushWordStep d e bs (2 ^ 524288) (2 ^ (e % 524288))) (n % d, wt (n / d) % 2) =
        let m := ls.foldl (fun acc s => (acc * 2 ^ e + if s.1 then 2 ^ e - 1 else 0) *
          4611686018427387904 + s.2) n
        (m % d, wt (m / d) % 2)
  | [], _, _ => rfl
  | s :: rest, n, hlt => by
    simp only [List.foldl_cons]
    rw [pushWordStep_spec d e n bs s hd (hlt s (by simp)) hbs]
    exact foldl_pushWordStep_spec d e bs hd hbs rest _ (fun x hx => hlt x (by simp [hx]))

/-- 预计算基数表与大块 2^524288 后，执行第 20 列分块长除法奇偶性验证。 -/
private def evalParity20 (r : ℕ) : ℕ :=
  let e := r - 62
  let sqs := (mkSqList 16 256).reverse
  let base := match sqs with | b :: _ => b * b | [] => 1
  let rbase := 2 ^ (e % 524288)
  (word20.reverse.foldl (pushWordStep 9280784638125 e sqs base rbase) (0, 0)).2

private theorem evalParity20_eq (r : ℕ) (hr : 62 ≤ r) :
    evalParity20 r = wt ((2 ^ r).descFactorial 20 / 9280784638125) % 2 := by
  unfold evalParity20
  have hsqs_pow : ∀ x ∈ (mkSqList 16 256).reverse, ∃ j, x = 2 ^ j := by
    intro x hx
    rw [List.mem_reverse] at hx
    exact mkSqList_pow 16 8 x (by simpa [show (256 : ℕ) = 2 ^ 8 by decide] using hx)
  have hbase : (match (mkSqList 16 256).reverse with | b :: _ => b * b | [] => 1) = 2 ^ 524288 := by
    have haux : ∀ j k, (match (mkSqList (j + 1) (2 ^ k)).reverse with | b :: _ => b * b | [] => 1) =
        2 ^ (k * 2 ^ (j + 1)) := by
      intro j
      induction j with
      | zero =>
        intro k
        simp [mkSqList, ← pow_add, mul_two]
      | succ j ih =>
        intro k
        rw [mkSqList, List.reverse_cons]
        have hne : (mkSqList (j + 1) (2 ^ k * 2 ^ k)).reverse ≠ [] := by
          simp [mkSqList]
        cases hrev : (mkSqList (j + 1) (2 ^ k * 2 ^ k)).reverse with
        | nil => exact absurd hrev hne
        | cons b bs =>
          have h1 := ih (k + k)
          rw [pow_add, hrev] at h1
          dsimp only at h1
          change b * b = _
          rw [h1]
          congr 1
          ring
    have h := haux 15 8
    simpa [show (256 : ℕ) = 2 ^ 8 by decide, show (8 * 2 ^ 16 : ℕ) = 524288 by decide] using h
  simp only [hbase]
  have h0 : (0, 0) = (0 % 9280784638125, wt (0 / 9280784638125) % 2) := by rfl
  rw [h0, foldl_pushWordStep_spec 9280784638125 (r - 62) _ (by decide) hsqs_pow word20.reverse 0
    (by intro s hs; rw [List.mem_reverse] at hs; revert s hs; decide)]
  simp only []
  have hfold : word20.reverse.foldl (fun acc s =>
      (acc * 2 ^ (r - 62) + if s.1 then 2 ^ (r - 62) - 1 else 0) * 4611686018427387904 + s.2) 0 =
      (2 ^ r).descFactorial 20 := by
    rw [List.foldl_reverse]
    have h := falling20 (2 ^ (r - 62)) 4611686018427387904 (by positivity) rfl
    have hB : (4611686018427387904 : ℕ) = 2 ^ 62 := by decide
    rw [hB, ← pow_add, Nat.sub_add_cancel hr] at h
    exact h
  rw [hfold]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem cert20 (r : ℕ)
    (hr : r ∈ ([6259145, 12382745, 18506345, 24629945] : List ℕ)) :
    (Nat.digits 2 ((2 ^ r).descFactorial 20 / 9280784638125)).count 1 % 2 = 0 := by
  change wt _ % 2 = 0
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl <;> (rw [← evalParity20_eq _ (by decide)]; decide +kernel)

private theorem ord2_d20 : 2 ^ 15309000 % 9280784638125 = 1 := by
  rw [← modPow_eq]
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem hit20 (t : ℕ) (ht : 62 ≤ t)
    (hr : (t - 62) % 30618000 + 62 ∈ ([6259145, 12382745, 18506345, 24629945] : List ℕ)) :
    OeisA249609.isEvil ((2 ^ t).choose 20) = true := by
  apply (periodic_column (a := t) (k := 20) (t := 62) (l := 15309000) (d := 9280784638125)
    (z := 18) (ds := word20) ht (by decide) ord2_d20 (by dsimp only [word20]; decide)
    (fun e => by rw [pow_add]; exact falling20 (2 ^ e) (2 ^ 62) (by positivity) (by decide))
    (by decide)).2
  exact cert20 _ hr

/-- 剩余子问题 1：q % 18900 = 41。 -/
def H1 : Prop :=
  ∀ q : ℕ, q % 18900 = 41 →
    ∃ k ∈ List.range' 1 (2 ^ (3240 * q + 2705)),
      OeisA249609.isEvil ((2 ^ (3240 * q + 2705)).choose k) = true

/-- 剩余子问题 2：q % 18900 = 9491。 -/
def H2 : Prop :=
  ∀ q : ℕ, q % 18900 = 9491 →
    ∃ k ∈ List.range' 1 (2 ^ (3240 * q + 2705)),
      OeisA249609.isEvil ((2 ^ (3240 * q + 2705)).choose k) = true

theorem main : H1 → H2 → OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1.H1 := by
  intro h1 h2 q hq
  have hbig : 20 ≤ 2 ^ (3240 * q + 2705) :=
    le_trans (by decide : 20 ≤ 2 ^ 5) (Nat.pow_le_pow_right (by decide) (by omega))
  have hm : q % 9450 = 41 + 1890 * (q / 1890 % 5) := by omega
  have hlt : q / 1890 % 5 < 5 := Nat.mod_lt _ (by decide)
  have k20 : (3240 * q + 2705 - 62) % 30618000 + 62 = 135545 + 6123600 * (q / 1890 % 5) := by
    omega
  generalize q / 1890 % 5 = m at hm hlt k20
  interval_cases m
  · by_cases hq2 : q % 18900 = 41
    · exact h1 q hq2
    · exact h2 q (by omega)
  · exact witness _ 20 (by decide) hbig (hit20 _ (by omega) (by rw [k20]; decide))
  · exact witness _ 20 (by decide) hbig (hit20 _ (by omega) (by rw [k20]; decide))
  · exact witness _ 20 (by decide) hbig (hit20 _ (by omega) (by rw [k20]; decide))
  · exact witness _ 20 (by decide) hbig (hit20 _ (by omega) (by rw [k20]; decide))

end OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1
