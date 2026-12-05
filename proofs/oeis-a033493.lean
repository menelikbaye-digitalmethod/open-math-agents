import OMAStatements.S_oeis_a033493

/-!
For a first-hit trajectory, equal eleven-step images cannot occur at distinct
indices at least eleven steps from the end. Encode each term by its block of
2048 and the affine map of its low bits. This gives distinct, inexpensive
integer labels and hence a quadratic lower bound for the trajectory sum.

For k ≥ 1200 there are L = k-10 distinct labels; their sum is at least
L(L-1)/2. Individually they satisfy 2048 * code(x) ≤ 1000*x + 5000.
For shorter paths we check starts through 2400. Every larger start has
a successor greater than 72, where the inductive inequality is strict.

The packed certificate below can be reconstructed by visiting residues
0,...,2047 in order. Starting at (2048,r), update the coefficient and offset
of the affine function eleven times. Give each new pair the next label,
starting at zero. Pack the labels into consecutive ten-bit fields, low field
first, and their first representative residues into eleven-bit fields.
The kernel checks the resulting tables against the actual Collatz map.
-/

open Finset Function OMA.S_oeis_a033493

namespace TrajectorySum

private abbrev T := collatz

private def slope : ℕ → ℕ → ℕ
  | 0, _ => 1
  | j+1, r => (if r % 2 = 0 then 1 else 6) * slope j (T r)

private theorem affine (j r q : ℕ) :
    T^[j] (2^j*q+r) = slope j r * q + T^[j] r := by
  induction j generalizing q r with
  | zero => simp [slope]
  | succ j ih =>
    rw [iterate_succ_apply, iterate_succ_apply]
    by_cases e : r % 2 = 0
    · have h : T (2^(j+1)*q+r) = 2^j*q+T r := by
        have he : (2^(j+1)*q+r)%2 = 0 := by
          rw [pow_succ, Nat.mul_right_comm (2^j) 2 q]
          omega
        simp only [T, collatz, if_pos he, if_pos e]
        rw [pow_succ, Nat.mul_right_comm (2^j) 2 q]
        omega
      rw [h, ih]
      simp [slope, e]
    · have h : T (2^(j+1)*q+r) = 2^j*(6*q)+T r := by
        have he : (2^(j+1)*q+r)%2 ≠ 0 := by
          rw [pow_succ, Nat.mul_right_comm (2^j) 2 q]
          omega
        simp only [T, collatz, if_neg he, if_neg e]
        rw [pow_succ]
        ring
      rw [h, ih]
      simp [slope, e]
      ring

private def labels : ℕ := 0xf83dff7bdef77dbf73dbf6bdaf63d8f67d9f43d8f5fd6f5bd6f57d0f53d0f4fd2f4bd2f07c1f47d0f3fcff33ccf3bccf37ccf2fcbf07c1f2bcaf27c1f23c8f17c5f1fc5f1bc5f13a2e8ba2f0fc3f0bc1f03bfefbbeef7b9ef3b9eefbbee7b9eebbaeebb9ee3b7edfb7edba2ed7a2ed3b3ecfb3ecbb2ec7a2ec3afebfafebbaaeb7aaeb3aceabaaeafabeafaaea7a9d9765ea365e9f65e9ba5e97a5e93a4e8fa2e87a0e7f9fe7b9ce779ce6f9be4b92e6b9ae4b92e6798e6398e5f92e5b92e5794e5394e5394e4f92e4791e3b8ee438ee3f8ee378dd9765e338ce2f65e2b8ae2388e1b88e2788e1f86e1b86e1785dd765e1383e0380e0b80e0780dff7fdd775dfb7edfb75df77cdf37cdef75deb75de778de378ddf77ddb75dd373dcf73dcb6edc76edc370dbb6edbf6fdab6edb76ddab6adb36adaf6ada768da368d9f67d9b65d9363d8b62d875fd835fd7b5ed735cd775dd535cd6f5ad6b5ad6754d6354d5f56d5b56d1745d5754d4f53d4350d4b50d4750d3f4fd1745d3b4ed3745d334cd2348d2f48d2b48d2748d2348d1f47d1b45d1343d0b42d073dd033dcff3fcf73dcfb3ecfb3dcf33bcef3bceae9ce6e9ce337cdf37cdb36cd6e9cd333ccf33ccb2fcc72fcaf2bcbf2fcc330cc32fcbb2ecaf2bcb72bcb32bcab29ca729ca328c9ee9c9b25c9324c8f21c8b21c8320c7b1ec7f1fc231ec771cc731cc6f08c6b08c6718c6318c6318c5f08c5b16c4f13c5713c5313c4b12c2308c4711c4308c3f0fc370dc2f0dc3b0dc330bc2f0bc2b0ac2708c1f06c0f03c1703c1303c0b02be6f9c0701c06f9c02ffbfeffbfaf9bf6f9bf2fbbeefbbcaf2beaf9be2f7bdef7bdaf2bd6f2bd2f4bcaf2bcef3bbaf2bc6f1bbaeebc2eebbeeebb6ecbb2ecbaeebbaae9ba2e7b9ae6b96e3b92e3b8ae2b82e0b86e1b62e0b7edeb7adeb76d8b72d8b6edab6adab26c9b66d8b5ed7b52d4b5ad4b56d4b4ed3b26c9b4ad2b46c9b42d0b36cdb3ecdb3acdb32a9aa6a9b2ecbb2ac9b22c7b1ac6b16c1b12c1b0ec3b06c1b0ac2b0ac1b02bfafebfafaa9af6a9af2bbaeebbaeabaae6a9ae2b7adeb7adab2ad6b2ad2b4acab2aceb3aceb2ac6b1abaaeac2aeabeaeab6acab2acaaeabaaaa9aa2a7a9aa6a96a3a92a3a8aa2a6699a86a1a6699a829fa7e9fa7a99a7699a729ba6e9ba6e9ba6a99a6298a5695a5e95a5a95a52947c5f1a4e93a49f1a4691a3e8fa368fa428fa3a8da368da328c9f1f1a2e8aa1e87a2687a2287a1a869f27ca1685a167ca1283a0e83a0a7ca067ca027f9fe7f9fa7e9f67c9ee7a9ea7a9e6759e2759de779d6759da769c6759d2749c6719ce719ca719c26f9be6f9ba6e9b5f19b26b9aa6a9a6679a26799a6699264996659726498e6298a629865c9825c97e5e97a5e8be2f9765c96e5b9625896a589665895e578be2f95a569562f952549425094e5094a50946509425093e4f93a2f9364c92e4b92a46926469224891a4691e4791e46916449124490e2f90a2f90640902408fe3f8fa2f8f63c8f23c8ee388ea388d2348e2388e6398e6388de378d2348da348d6348ce328ca328c6318c22f8ba2d8b22c8ae298aa298a22889a2689e2784226896248922488e1088a1088620882208822087e1087a1e86e1b8761b8721b86a1a84210866198621085e178561584e1585a158521384e1384a128461083e0e82e0b8360b8320b82a0a8060182609826018220781e0781a01816018120380e037e9fa80a01801ff7fdff7f9fa7f5fa7f1fc7e9fa7edfb7d9fa7e5f97d9f67e1f67ddf67d5f47d1f47cdf37c9f17c1ef7b9ee7b5eb7b1eb7a9ea7a1e87a5e9781e879de6799e6795e0791e078de2789e2745d1785e077ddf771dc779dc775dc76ddb745d1769da765d1761d8755d575dd5759d5751b26c9b274dd3749d1741cf739ce735c9731c972dcb725c9729ca729c9721c771dc7719b2715b2711c370dc3709c2705b2701bf6fdbf6f9ba6f5ba6f1bc6e9ba6edbb6edba6e5b95d5756e1756dd756d9b56d5b56d1b46cdb26c5b06bdaf6b9ac6b5ac6adab689a26a9aa689a26a5a86a1a869da2699a2695a4691a4691a468da2685a16799e6819e67d9e6759d5d5756719c66d756699a66198659986659865d966599665595615756519364190649906459063d8f615856398e639856358c6318c62d8562985625886218861d87619856118360d836097e6057e601805f97e5fd7f5e97e5f57d5e97a5f17a5ed7a5e5785e1785dd775d9755d1735c9725c56f5c16f5b96e5b16c5b56d5916c5ad6a5a96a5a5645a16459d6659966555555956458d6358160589605856057d5f555555795e575555715c5615856d5856958565585615855d575595555153549525454d5414d53d4f5354d5394e5394d5314b52d4b528f9524f95214751d4751946514f95114350d435093f5053f4ed3b4fd3f501405013f4f93e4ed3b4f53b4f13b4e9394e5394e1384dcf94d9354d1344cd314c9314c1304b92e4bd2f4612e4b52c4b12c4ad184a9184a5284a1284a12849d184992648d2349523491234892246118485214811847d1f4751d46d1d4791d4711b46d1b4691a4651845d1644d134551345113449124250944511445094410f43d0f43909435094310b42d0b40902429094210741d074190241502411044090240d033f902405013f8fe400fe3fcfe3f4fc3f0fc3ecfb3e8f93e0f73d8f63d4f33d0f33c8f23c0f03c4f13a0f03bcee3b8ee3b4e83b0e83acea3a8ea364d93a4e839ce7390e4398e4394e438ce3364d9388e2384d9380e0374dd37cdd378dd370b92e4b936cdb368d9360d7358d6354d1350d134cd3344d1348d2348d1340cf33ccf338b9334b9330cb32ccb328ca324b9320c731cc7318c2314c2310c4308c230cc330cc2304c12f8be300be2fcbe2f4bc2f0bc2ecbb2e8b92e0b72d8b62d4b32d0b32c8b22a4a92c4b12a4a92c0af2bcaf2b8a92b4a92b0ab2acab2acab2a8a92a0a8294a529ca5298a5290a41f07c28ca32887c284a127c9f2749f2809f2789d2749d2709c2307c26c9a25c972649726097258962308c254952548c2509324c932488c2448c2408f23c8f2388e2348c22c8a2288a224852208521c87214852188620485210842048120c81208812007f1fc7f1f87e1f47c1ec7a1e4791e0761dc761d4751cc731d0741ac731c8711c4711c06b1bc6b1b86d1b46d0f83e1b06b1a86a19c671a4671a067198660f83e194651903e18c6317c5f1885f1845f1805f17c5f1785e1743e1705b1685a164551605515c571545515856158551505314c531483e1443e1404f13c4f1384e1343e1304b12c4b128471244710c4311c4712048120471184610c4311443110431084110441100400fc3e0f43c0ec3b0e8380e4380dc370d4350d83607c350d0330cc330c81f0c41f0c02f0bc2f0bc2f0b81f0b42d0a82a0b02a0ac2a0a42907c1f0a02809c1f0982609024088240942408c2208822084210801f0781d0681a0701a06c1a0641904010060180601005c1605816054100501004c1204812024090441003c0e0380e034090300902c0b024090280a01409020080140501c05018050100300c030080200400

private def representatives : ℕ := 0x7ffffdff3fdff9ff1fdbf97f0fdffb3f5fe9fcff93f0fe0fbdf6fecfd8fadf4be8fcef97f27e47c7f85f07e07bff7def3ddfb9f6dec7d87aff59eafd4fa7f49e8bd0f9ff39e6fccf96f23e43c778bf13e1fc2782f03e03bff7eef9defbcf78eeddcbb7f6ced7da7b3f62ec3d83af75beb3d63ab752ea3d3ba4f48e8fd13a173fe7dcef9cf38e6dcc797f2ce57ca793f24e45c879071fe39c6f8cf16e25c438770be13c2383f04e05c07806ffdfdbf37def9df1bdb796f0ddfbb375ee9dcfb9370ee0dbdb6f6ced8dadb4b68eced97b2763ec4d85b07606bfd7daf35deb9d6dac7586afd59aaf54ea7d49a8b50e9fd39a6f4ce91d21a3b45e89d11a1f42682d039ff3f67ccf79e73c676ce59c337e6ccd79a733e62cc397b2de59cb195b29651c9d92724647c8990b20e40c7f8fb1de39c718db18e2fc598af14e27c498871061fc3986f0ce16c258430760bc1382303e04c05807005ffbfd7f2fddf9bf17daf95f0bdf7b2f5de9bcf792f0de0bbd76eecdd8bad74ae8dceb97726e45c7b85706e05bfb7d6f2dddb9b6d6c6d85afb596aed4da7b4968ad0d9fb3966eccd96b23642c758bb13622c3d84b05606c057fafd5f2bdd79af15dab956fad95aeb4d67ac5586b055eab7566ac556aa5546a7549a9151ea2542a7f4fa9dd39a714da98d2fa594ae94d27a4948a90d20a3f4728dd19a2d44a8850ea1742684507a0940a80cff9fd3f27dcf99f13da794f09df3b275ce99cf39270ce09bd36e6ccd89ad34a68cce99732663cc49853065fcbe9792ee5ccb69632c257cac9572a653ca49452864fc9c93726648c9091d22e44c8890f212414819011fe3f47c8f71e63c4768e51c237c6c8d71a633c628c317a2dc598b115a2945189d1262444788910a20c4087f0fa1dc398710da18c2f8590ae14c278490861041f83906e0cc168250420740b81302203c04805006003ff7fcff1fdbf97f0fd9f93f07defb1f5be97cef91f0be07bcf6decbd87acf49e8bce796f25e43c7784f05e03bf77cef1ddbb976cec5d83af758eadd4ba7748e89d0b9f738e6dccb96722e41c738b712e1dc2382702e01bfb7e6f8dedbcb786ecdc9b7b6c6d6da5b3b626c2d81af35b6b2d61ab3526a2d39a4b4868ed11a133f67cced9cb3866ccc597b2c656ca593b24644c859031f638c6d8cb16624c418730b612c2183b04604c05802ff5fcbf17daf95f0bd9792f05debb175ae95ceb9170ae05bcb6d6cad85acb4968ace596b2563ac4584b05602bf57caf15dab956cac5582af558aad54aa7548a8950a9f538a6d4ca91520a3945a89510a1d422825029fd3f27c4f69e53c2764e49c137a6c4d69a533a624c29792da594b09592925149c9252424748890920a4047e8f91da394708d918a2f4588ad14a274488851021f43886d0ca164248410720b41282103a04404805001ff3fc7f0fd9f93f07d8f91f03de7b0f59e93ce790f09e03bc76cec9d83ac748e89ce396724e41c7384704e01bf37c6f0dd9b936c6c4d81af3586acd49a7348688d099f33866ccc996322640c718b312620c3984304604c017f2fc5f0bd9792f05d8b916f2d85acb49672c4584b015e2b6564ac1562a4544a714929051ca214227e4f89d9392704d89892f2584ac949272484889092023e4708d91922c4488810e21642484107208408809001fe3f87e0fb1f23e07b0f21e03bc760eb1d239c720e11c03786d8d91b0358690d119c32c648c7188308608bf17c2f05d8b916c2c4580af1582ac548a71482885089f13826c4c8911202384588911021c420821022003f87e0f81ec3c8780ec1c83806f0d81ac348670c41842f05b0b21602b0520a21382484808e110210410800fc1f03b0720e01b03105e0b01582904e0901082003e0700d81902c0480800e0160240400700800800800

private def tag (r : ℕ) := (labels >>> (10*r)) % 1024
private def rep (l : ℕ) := (representatives >>> (11*l)) % 2048

private def Block (P : ℕ → Prop) (a e : ℕ) := ∀ i : Fin (2^e), P (a+i.val)

private theorem join {P : ℕ → Prop} {a e : ℕ} (left : Block P a e)
    (right : Block P (a+2^e) e) : Block P a (e+1) := by
  intro i
  have bound : i.val < 2^e * 2 := lt_of_lt_of_eq i.isLt (pow_succ 2 e)
  by_cases h : i.val < 2^e
  · exact left ⟨i.val,h⟩
  · have hi : i.val-2^e < 2^e := by omega
    have eqn : a+2^e+(i.val-2^e) = a+i.val := by omega
    simpa only [eqn] using right ⟨_,hi⟩

private def goodLabel (r : ℕ) : Prop :=
    tag r < 1000 ∧ 2048*tag r ≤ 1000*r+5000 ∧
    slope 11 r = slope 11 (rep (tag r)) ∧
    T^[11] r = T^[11] (rep (tag r))

private theorem labelRoot : Block goodLabel 0 11 := by
  iterate 6 (all_goals apply join)
  all_goals unfold Block goodLabel; decide +kernel

private theorem table (i : Fin 2048) : goodLabel i.val := by
  simpa only [Nat.zero_add] using labelRoot i

private def code (x : ℕ) := 1000*(x/2048) + tag (x%2048)

private theorem code_le (x : ℕ) : 2048*code x ≤ 1000*x+5000 := by
  have h := (table ⟨x%2048, by omega⟩).2.1
  dsimp only at h
  unfold code
  omega

private theorem decode {x y : ℕ} (h : code x = code y) : T^[11] x = T^[11] y := by
  have hx := table ⟨x%2048, by omega⟩
  have hy := table ⟨y%2048, by omega⟩
  change goodLabel (x%2048) at hx
  change goodLabel (y%2048) at hy
  unfold goodLabel at hx hy
  unfold code at h
  have hq : x/2048 = y/2048 := by omega
  have ht : tag (x%2048) = tag (y%2048) := by omega
  have expand (n : ℕ) : T^[11] n =
      slope 11 (n%2048)*(n/2048) + T^[11] (n%2048) := by
    have eqn : 2^11*(n/2048)+n%2048 = n := by omega
    simpa only [eqn] using affine 11 (n%2048) (n/2048)
  rw [expand x, expand y, hx.2.2.1, hy.2.2.1, hx.2.2.2, hy.2.2.2, hq, ht]

private theorem distinct {n k i j : ℕ} (h : ReachesOneIn n k)
    (hi : i ≤ k) (hj : j ≤ k) (eqv : T^[i] n = T^[j] n) : i = j := by
  have impossible (a b : ℕ) (hlt : a < b) (hb : b ≤ k)
      (eqv : T^[a] n = T^[b] n) : False := by
    apply h.2 ((k-b)+a) (by omega)
    change T^[(k-b)+a] n = 1
    rw [iterate_add_apply, eqv, ← iterate_add_apply, Nat.sub_add_cancel hb]
    exact h.1
  rcases lt_trichotomy i j with lt | eq | gt
  · exact (impossible i j lt hj eqv).elim
  · exact eq
  · exact (impossible j i gt hi eqv.symm).elim

private theorem triangle (s : Finset ℕ) : s.card*(s.card-1) ≤ 2*∑ i ∈ s, i := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s ha ih =>
    have na : a ∉ s := fun h => (lt_irrefl a) (ha a h)
    have sub : s ⊆ range a := fun x hx => mem_range.mpr (ha x hx)
    have ca : s.card ≤ a := by simpa using card_le_card sub
    rw [card_insert_of_notMem na, sum_insert na]
    cases hc : s.card with
    | zero => simp [hc] at *
    | succ m => rw [hc] at ih ca; simp at ih ⊢; nlinarith

private theorem sum_scale (g : ℕ → ℕ) (a m : ℕ) :
    (∑ i ∈ range m, a*g i) = a*∑ i ∈ range m, g i := by
  induction m with
  | zero => simp
  | succ m ih => simp [sum_range_succ, ih, Nat.mul_add]

private theorem long_sum {n k : ℕ} (h : ReachesOneIn n k) (hk : 1200 ≤ k) :
    k^2 < trajSum n k := by
  let L := k-10
  let f := fun i => code (T^[i] n)
  have inj : Set.InjOn f (range L : Finset ℕ) := by
    intro i hi j hj eqv
    have hi' := mem_range.mp hi
    have hj' := mem_range.mp hj
    have eq' := decode eqv
    rw [← iterate_add_apply, ← iterate_add_apply] at eq'
    have := distinct h (i := 11+i) (j := 11+j) (by dsimp [L] at hi'; omega)
      (by dsimp [L] at hj'; omega) eq'
    omega
  have tr := triangle ((range L).image f)
  rw [card_image_of_injOn inj, card_range, sum_image inj] at tr
  have weight := sum_le_sum (s := range L) (fun i _ => code_le (T^[i] n))
  simp only [sum_add_distrib, sum_scale, sum_const, card_range, Nat.nsmul_eq_mul] at weight
  have sub : range L ⊆ range (k+1) := range_mono (by dsimp [L]; omega)
  have total : (∑ i ∈ range L, T^[i] n) ≤ trajSum n k :=
    Finset.sum_le_sum_of_subset_of_nonneg sub (by intros; omega)
  have scaled : 2048*(L*(L-1)) ≤ 2*(1000*trajSum n k + L*5000) := by
    change L*(L-1) ≤ 2*∑ i ∈ range L, code (T^[i] n) at tr
    omega
  have e1 : L+10 = k := by dsimp [L]; omega
  -- The difference has positive coefficients in k - 1200.
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hk
  have lval : L = 1190+d := by omega
  have lm : L-1 = 1189+d := by omega
  rw [lm, lval, hd] at scaled
  rw [hd]
  nlinarith

-- A terminating calculation records its first hitting time and inclusive sum.
private def stats : ℕ → ℕ → Option (ℕ × ℕ)
  | 0, n => if n = 1 then some (0, 1) else none
  | fuel+1, n => if n = 1 then some (0, 1) else
      (stats fuel (T n)).map fun (k,s) => (k+1,n+s)

private theorem tail_hit {n k : ℕ} (h : ReachesOneIn n (k+1)) : ReachesOneIn (T n) k := by
  constructor
  · simpa only [iterate_succ_apply] using h.1
  · intro j hj
    simpa only [iterate_succ_apply] using h.2 (j+1) (by omega)

private theorem sum_step (n k : ℕ) : trajSum n (k+1) = n + trajSum (T n) k := by
  unfold trajSum
  rw [sum_range_succ']
  simp only [T, iterate_succ_apply, iterate_zero_apply]
  omega

private theorem stats_correct {n k fuel t s : ℕ} (h : ReachesOneIn n k)
    (eqv : stats fuel n = some (t,s)) : t=k ∧ s=trajSum n k := by
  induction fuel generalizing n k t s with
  | zero =>
    simp only [stats] at eqv
    split at eqv
    next hn =>
      have hk : k=0 := by
        by_contra! pos
        exact h.2 0 (by omega) (by simpa using hn)
      subst n; subst k
      simp [trajSum] at eqv ⊢
      omega
    next => contradiction
  | succ fuel ih =>
    by_cases hn : n=1
    · have hk : k=0 := by
        by_contra! pos
        exact h.2 0 (by omega) (by simpa using hn)
      subst n; subst k
      simp [stats, trajSum] at eqv ⊢
      omega
    · cases k with
      | zero => exact (hn (by simpa using h.1)).elim
      | succ k =>
        simp only [stats, if_neg hn] at eqv
        cases hh : stats fuel (T n) with
        | none => simp [hh] at eqv
        | some p =>
          obtain ⟨a,b⟩ := p
          obtain ⟨rfl,rfl⟩ := ih (tail_hit h) hh
          simp [hh, sum_step] at eqv ⊢
          omega

private def smallCheck (n : ℕ) : Bool :=
  if n=0 then true else
    match stats 200 n with
    | none => false
    | some (k,s) => decide ((s=k^2 ↔ n=3) ∧ (72<n → k^2<s))

-- A power-of-two block covers the finite range. Values above 2400 require no check.
private def goodStart (n : ℕ) : Prop := 2400 < n ∨ smallCheck n = true

private theorem startRoot : Block goodStart 0 12 := by
  iterate 7 (all_goals apply join)
  all_goals unfold Block goodStart; decide +kernel

private theorem finiteCheck (i : Fin 2401) : smallCheck i.val = true := by
  have r := startRoot ⟨i.val, by have := i.isLt; change _ < 4096; omega⟩
  change 2400 < 0+i.val ∨ smallCheck (0+i.val) = true at r
  simpa only [Nat.zero_add] using r.resolve_left (by have := i.isLt; omega)

private theorem small_start {n k : ℕ} (hn : 0<n) (hn' : n ≤ 2400)
    (h : ReachesOneIn n k) : (trajSum n k = k^2 ↔ n=3) ∧ (72<n → k^2<trajSum n k) := by
  have test := finiteCheck ⟨n, by omega⟩
  change smallCheck n = true at test
  unfold smallCheck at test
  rw [if_neg (by omega)] at test
  cases eqv : stats 200 n with
  | none => simp [eqv] at test
  | some p =>
    obtain ⟨a,b⟩ := p
    obtain ⟨rfl,rfl⟩ := stats_correct h eqv
    simpa only [eqv, decide_eq_true_eq] using test

private theorem short_sum {k n : ℕ} (hk : k < 1200) (hn : 0<n) (h : ReachesOneIn n k) :
    (trajSum n k = k^2 ↔ n=3) ∧ (72<n → k^2<trajSum n k) := by
  induction k generalizing n with
  | zero =>
    have eq : n=1 := by simpa using h.1
    exact small_start hn (by omega) h
  | succ k ih =>
    by_cases small : n ≤ 2400
    · exact small_start hn small h
    · have big : 72 < T n := by unfold T collatz; split <;> omega
      have lower := (ih (by omega) (by omega : 0<T n) (tail_hit h)).2 big
      have strict : (k+1)^2 < trajSum n (k+1) := by rw [sum_step]; nlinarith
      constructor <;> omega

end TrajectorySum

theorem OMA.solution : type_of% @OMA.S_oeis_a033493.main := by
  intro n k hn h
  by_cases hk : k < 1200
  · exact (TrajectorySum.short_sum hk hn h).1
  · have neq : n ≠ 3 := by
      intro eq
      subst n
      exact h.2 7 (by omega) (by decide)
    have hsum := TrajectorySum.long_sum h (by omega)
    omega
