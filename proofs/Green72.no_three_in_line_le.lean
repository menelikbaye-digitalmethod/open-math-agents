import FormalConjectures.GreensOpenProblems.«72»

namespace G72
abbrev Pt := ℕ × ℕ

def key (a b : Pt) : ℕ :=
  if b.1 = a.1 then 0 else
    let r : ℚ := ((b.2 : ℚ) - a.2) / ((b.1 : ℚ) - a.1)
    1 + r.den + 64 * (r.num + 60).toNat

def fresh : ℕ → List ℕ → Bool
  | _, [] => true
  | seen, k :: ks => !seen.testBit k && fresh (seen ||| 2 ^ k) ks

def good : List Pt → Bool
  | [] => true
  | a :: xs => fresh 0 (xs.map (key a)) && good xs

private theorem fresh_sound {l : List ℕ} {seen : ℕ} (h : fresh seen l = true) :
    l.Nodup ∧ ∀ k ∈ l, seen.testBit k = false := by
  induction l generalizing seen with
  | nil => simp
  | cons k ks ih =>
    obtain ⟨hk, ht⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨nd, bits⟩ := ih ht
    refine ⟨List.nodup_cons.2 ⟨fun hm => by have := bits k hm; simp at this, nd⟩, fun i hi => ?_⟩
    rcases List.mem_cons.mp hi with rfl | hi
    · simpa using hk
    · have := bits i hi; rw [Nat.testBit_or, Bool.or_eq_false_iff] at this; exact this.1

private theorem good_sound {xs : List Pt} (ok : good xs = true) {a b c : Pt} (sub : [a, b, c].Sublist xs) :
    key a b ≠ key a c := by
  induction xs with
  | nil => simp at sub
  | cons x xs ih =>
    obtain ⟨hr, ht⟩ := Bool.and_eq_true_iff.mp ok
    cases sub with
    | cons _ h => exact ih ht h
    | cons_cons _ h => simpa using (fresh_sound hr).1.sublist (h.map (key a))

private theorem onLine {S : Set (ℝ × ℝ)} (h : Collinear ℝ S) {a b c : Pt}
    (ha : ((a.1 : ℝ), (a.2 : ℝ)) ∈ S) (hb : ((b.1 : ℝ), (b.2 : ℝ)) ∈ S) (hc : ((c.1 : ℝ), (c.2 : ℝ)) ∈ S)
    (hab : a ≠ b) (hac : a ≠ c) : key a b = key a c := by
  rw [collinear_iff_exists_forall_eq_smul_vadd] at h; obtain ⟨o, v, line⟩ := h
  obtain ⟨i, hi⟩ := line _ ha; obtain ⟨j, hj⟩ := line _ hb; obtain ⟨k, hk⟩ := line _ hc
  have cd (p : Pt) (t : ℝ) (e : ((p.1 : ℝ), (p.2 : ℝ)) = t • v +ᵥ o) :
      (p.1 : ℝ) = t * v.1 + o.1 ∧ (p.2 : ℝ) = t * v.2 + o.2 := ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩
  have eqR : (a.1 : ℝ) * b.2 + b.1 * c.2 + c.1 * a.2 = b.1 * a.2 + c.1 * b.2 + a.1 * c.2 := by
    rw [(cd _ _ hi).1, (cd _ _ hi).2, (cd _ _ hj).1, (cd _ _ hj).2, (cd _ _ hk).1, (cd _ _ hk).2]; ring
  have eqQ : (a.1 : ℚ) * b.2 + b.1 * c.2 + c.1 * a.2 = b.1 * a.2 + c.1 * b.2 + a.1 * c.2 := by exact_mod_cast eqR
  have cross : ((b.2 : ℚ) - a.2) * ((c.1 : ℚ) - a.1) = ((c.2 : ℚ) - a.2) * ((b.1 : ℚ) - a.1) := by linarith only [eqQ]
  by_cases hb' : b.1 = a.1
  · have by' : (b.2 : ℚ) ≠ a.2 := fun e => hab (Prod.ext hb'.symm (by exact_mod_cast e.symm))
    rw [hb', sub_self, mul_zero] at cross
    have hc' : c.1 = a.1 := by exact_mod_cast sub_eq_zero.mp ((mul_eq_zero.mp cross).resolve_left (sub_ne_zero.mpr by'))
    simp [key, hb', hc']
  · have bx : (b.1 : ℚ) - a.1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hb')
    have hc' : c.1 ≠ a.1 := fun e => by
      rw [e, sub_self, mul_zero] at cross
      exact hac (Prod.ext e.symm (by exact_mod_cast (sub_eq_zero.mp ((mul_eq_zero.mp cross.symm).resolve_right bx)).symm))
    simp only [key, if_neg hb', if_neg hc', (div_eq_div_iff bx (sub_ne_zero.mpr (by exact_mod_cast hc'))).2 cross]

private def unpack : ℕ → ℕ → ℕ → List Pt
  | 0, _, _ => []
  | k + 1, i, m =>
    let v := m % 4096
    (i, v / 64) :: (i, v % 64) :: unpack k (i + 1) (m / 4096)

private def tbl : List ℕ := [
  0x42002001,
  0x42003003042,
  0x430c4001084002,
  0xc5043105001084002,
  0x1060421060020c5005043,
  0xc5105001047006187083084,
  0x1050871470020081880430460c4,
  0x1050870480c60090090c6048087105,
  0x14814824a0c404324a107187002006042,
  0x841870090c600a20a04304b14808b1051c9,
  0x1880cb0c70421cc20a00c08400528b149049106,
  0x2090c62090432cd2cd04718c00200228c1051ca105,
  0x14b08704a18e18c0090c404d28b14e08800810d1cc0c9,
  0x10a1cd1ce10a00330f18904234e18900330f14b04808814b,
  0xc624f24b1102cd08421004218a38f00830e0c500c14704728d,
  0x18710b1ce30f04424e01000224c1483d10510c83500850ca18d28b,
  0x28d10729030e0d100c0c52510021cb41204934f19204f1060882ce148,
  0x24c10619039104b2d00421d338f00a25310500c4520c82120850cd34f1ca,
  0x1cc2101472cf05200d45319220d0c54140890c409339110e18a28c3d424b001,
  0x20c10f1cc2d34d404504645424d00419001224d0854154550830cb28f1d228e20e,
  0x2cd1c83510c44133912940151cc49641405508600428f05608c1480c63931493d224b,
  0x24d28f10a0c63d21d50560563142100081554973902d30130d71473510943110861092ce,
  0x31305125329215029425404d4161cd0060030965584982d10882d710f10e0c818e14f1d7315,
  0x28d39314a1d50d335021908451800e2584560921d70c80502d904555701124c19611218f2d430f,
  0x1cf5151cd2cf0480c641a18c0964183940020045595d914b0490d73532514d645828e31210529221a,
  0x31618a11428f35325508311a08851a2d20db59b2ce3500050182500474d905761919220e14c1d74553d1,
  0x3d22902d35d80834d601620c2ce65b0883d50045db1d504561c1cd51a04339141219c18965a10525131428d,
  0x3d32cd3971d418865a21400669c39205c5590cd55d0db04945b14909d3100844982961055982971d04532cf00c,
  0x35420929745749c19b09c4182db3d21482da00169d41e25500e04475e11359930f0d318e0850d83191cd1d4556291,
  0x69f2d04951081913161563db08c61e51c20d45979f0870d529c61d00118e4970cb0474dd11025a2533995db28d3d4005,
  0x15d65c35441420f04624e2584a055f45d14b4d61075a008609e69e00a65c28d55b0cf04b00e21749769f4583103131070db,
  0x4994971182d151f1c93115dc00809c04755e2db1133530010c66de82139439d1960cc6a015f66114a41561a08d41625d28f20f,
  0x5564161c921514a3de61c5e039f46019e1ce0010035da49d04f2594e115020b7e286251b11c0910d408b18a11361d35a65b31230d,
  0xd73913dc7e30cf15939d08b5da21215035c0084d87627e135926205a2960840462d06e31d64de45b24c62119529e5200041d4495320,
  0x4130c93991df3973634db7211d91a330f08849a11f82251a3e40063187a401529008416029272255805e2dd0c825105735615d2d66e1454,
  0x4580642df59f51a39b0e024f49939e1551232120157230de28d12565d20c02161b1e20894254dd0a14201d731359c1622972d118f19a064354,
  0x3102a055e1d620c29704f66309425d8656198a61cb2d51600e608e1134944e26240231a145b6df00434e04525d4a40cd5e53dc69e41f21119c59a,
  0x5652d962735c3d739429b29f1d33578210e61957a40620a310945600c15f2226e74567a31251660c94a106418741a52021d31d4d94182da00f39c092,
  0x3573d526649d19a45a82475e1903261d90c741f5a81052a77200233650544d55270db16820c05e8e40122588653e109c62228b1083973a22d609f4d945b,
  0x4985173de2202a342011c4de3e60c55251e734e19d59d8676240100693a27e804a1db0286691510883133236dc0a21159260da2d636525919f2612da495457,
  0x7e44576e529052009c00e1e13546231270153d066216409e7a73692570528a62df1086294e105d0cc3281a521169b56a0e61d259d26372a3a82966a014f4d918b,
  0x3d672151819b26611e3a87a049756776a1d931f1472a506b0d161b2e309122902226b0a36a92204136a802a1a192631f4a404e1165192cd0dd3671624254d728f55c,
  0x59a31339d9254143261570de0e252220945f9eb2db1ea09d66836101742b8e819202c6a610905c56c2df1133ea0a546104535b8e42982a93a95671a061c1c83de660496,
  0x5a176b05545728e7a23da1d535d29292915a01c6657e916704832a66418b3529ab0ed02a0876e08a72540e196c1a810e21446d4e81096e34206264de2cf7e359c62c090317,
  0x29a3a216165f49362c2d05638a63dd4ee1e804809a76d0e572824e42a92a00d0e71575985e91eb86e10a11e82519226b05152c9ad1a701b45f20c2d97a30966dc3d5369320524,
  0x39c66271d4972e37a831514b25586761ba2b12982d26f3505a015b0ac0012919e905f2ac0e542e1887a5baf0ed52a3d97e202608f1ab10751720e6a692a6a31d132461d4933564e1,
  0x6a451e4e132351925f2ce4197a662b20d42a02d0e656a09696915f0486eeb2f4e2021107267a6c3f039d044095a2f46b1cb6ae19b2ad0f01a08e81582925e08a54675dc3643dd49c316,
  0x56641676235d1e22cd559a6d1db3102a7b2e828b3149a084a303128235d9083af123039e1937ab4e3069006baf61a3917e5049b6f5df0052510c52a78655aa10861c9263ea5243d46e12dc,
  0x5579a85ab45946461e9660936e7360056227046189122560398baf24f7ab1538f2a302328ad0ef15002a08a00f7ed1d48e90c46a449d42ea6cb312ea7314a52d77f030d51a3a16611dc28c6dd,
  0x7204278a72116706e82126e69ad49939f14f0421ef5694289320b0aad01529c82559d014147aaf109b2e7f359d3935e97b31890f104f2e329e12cc7292e5256a118d35886b2d80da8ab3113234d7,
  0x8243d26e02dc4d5b2f7267ec14736a2575b145286b1a37b301a3a8a333700021f03e96ea0c6097424772bb12992e512dcb412704c3266b405646e2538a30de76b2a7b6f2153981487e16295198a5414,
  0x4195a310e2e06f34627663eb3172d81d7b3292d8a73731ae35433005c0056e50df574aed1ac4b511487102326f20a0605b241ac356741698681ef0a83932110c97ae76a7a92a63d84e409a56a9f149f725,
  0x4295e22223a03187636de5af09236b8e524f77202d6b396b57628f56e14a0429260ef7351b214c5e81b039fab113005a1f3412d35b312219ec0212d10dc2761199ed4532e99341e061b4d97aa5a852e51f366,
  0x5ec69c3a55de2d58ea9ef4d918c59f35ccf59af16d5374241a831609a3f01697f39aed372550f097604ab760521f48ae0032511183b21e877586b3f14e70232b22110846ea621af17a42103548ac6604a96dd2e0,
  0x1986de4265ab3e35ed7384da31f46f7eb14cb700ca4a31283f682f0aa77186210e53553347820a0714f71b20651f7bb00271640e4ab45971db3b62580a9434566bb520bb3335926766c7a501c2e15693624a869d832,
  0x7a43934e869bbb13f31654af1287601e012c3dd2d25b8b74563088b32df819802942b5e27e524a63603624cb700f90e1bf051a5e23a94398730421cdc775a414c0639ee72a37567265c4752a75341aa20b79f4669ab55b,
  0x3226a66dd3e31f05599ed3b641a2f111b97143a1a24b3677bb292846c19e0632f545e0d400daf5cb9c384d60b892708a04814fb7a9b772916f5f97343a949620c0e11e863402a2557f626f82a12c3538652b35eb75f52062e,
  0x36751845ca2c4a12b293335e1a915673646632fd3b4dd0e08a4c392370ed03a2e36b219057a4201253d9c791ed3b408a8ac5b76eb066af526163007b3b813308b5d96f87a800732f56a15f9764b576e2172716a93d37ea8e752e
]

private def valid (n : ℕ) : Bool :=
  let xs := unpack n 0 (tbl.getD (n - 3) 0)
  decide xs.Nodup && decide (xs.length = 2 * n) && xs.all (fun p => decide (p.1 < n ∧ p.2 < n)) && good xs

private lemma of_all {l k n : ℕ} (h : (List.range' l k).all valid = true) (h1 : l ≤ n) (h2 : n < l + k) :
    valid n = true := List.all_eq_true.mp h n (List.mem_range'_1.mpr ⟨h1, h2⟩)

set_option maxHeartbeats 0 in set_option maxRecDepth 20000 in
private theorem c0 : (List.range' 3 27).all valid = true := by decide +kernel
set_option maxHeartbeats 0 in set_option maxRecDepth 20000 in
private theorem c1 : (List.range' 30 8).all valid = true := by decide +kernel
set_option maxHeartbeats 0 in set_option maxRecDepth 20000 in
private theorem c2 : (List.range' 38 6).all valid = true := by decide +kernel
set_option maxHeartbeats 0 in set_option maxRecDepth 20000 in
private theorem c3 : (List.range' 44 5).all valid = true := by decide +kernel
set_option maxHeartbeats 0 in set_option maxRecDepth 20000 in
private theorem c4 : (List.range' 49 4).all valid = true := by decide +kernel
set_option maxHeartbeats 0 in set_option maxRecDepth 20000 in
private theorem c5 : (List.range' 53 3).all valid = true := by decide +kernel
set_option maxHeartbeats 0 in set_option maxRecDepth 20000 in
private theorem c6 : (List.range' 56 3).all valid = true := by decide +kernel
set_option maxHeartbeats 0 in set_option maxRecDepth 20000 in
private theorem c7 : (List.range' 59 2).all valid = true := by decide +kernel

end G72

open G72 in
theorem OMA.solution : type_of% @Green72.no_three_in_line_le := by
  classical
  intro n lo hi
  have hv : valid n = true :=
    if h0 : n < 30 then of_all c0 (by omega) h0 else
    if h1 : n < 38 then of_all c1 (by omega) h1 else
    if h2 : n < 44 then of_all c2 (by omega) h2 else
    if h3 : n < 49 then of_all c3 (by omega) h3 else
    if h4 : n < 53 then of_all c4 (by omega) h4 else
    if h5 : n < 56 then of_all c5 (by omega) h5 else
    if h6 : n < 59 then of_all c6 (by omega) h6 else of_all c7 (by omega) (by omega)
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hv
  let xs := unpack n 0 (tbl.getD (n - 3) 0)
  have nd : xs.Nodup := hv.1.1.1
  have len : xs.length = 2 * n := hv.1.1.2
  have bds : ∀ p ∈ xs, p.1 < n ∧ p.2 < n := hv.1.2
  have ok : good xs = true := hv.2
  have allowed : Green72.AllowedSet 3 n xs.toFinset := ⟨fun p hp => bds p (List.mem_toFinset.1 hp), fun t ht hcard line => by
    let ys := xs.filter fun p => decide (p ∈ t)
    have feq : ys.toFinset = t := by ext p; simp [ys, and_iff_right_of_imp fun hp => List.mem_toFinset.1 (ht hp)]
    obtain ⟨a, b, c, h3⟩ := List.length_eq_three.mp (by rw [← List.toFinset_card_of_nodup (nd.filter _), feq, hcard] : ys.length = 3)
    have sub : [a, b, c].Sublist xs := h3 ▸ List.filter_sublist ..
    have ins {p : Pt} (hp : p ∈ [a, b, c]) : ((p.1 : ℝ), (p.2 : ℝ)) ∈ {r | ∃ i ∈ t, r = ((i.1 : ℝ), (i.2 : ℝ))} :=
      ⟨p, feq ▸ List.mem_toFinset.2 (h3 ▸ hp), rfl⟩
    have three : [a, b, c].Nodup := nd.sublist sub
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at three
    exact good_sound ok sub (onLine line (ins (by simp)) (ins (by simp)) (ins (by simp))
      (fun e => three.1 (Or.inl e)) (fun e => three.1 (Or.inr e)))⟩
  refine le_antisymm Green72.allowedSetSize_le (le_csSup ⟨n * n, ?_⟩ ⟨xs.toFinset, by rw [List.toFinset_card_of_nodup nd, len], allowed⟩)
  rintro r ⟨s, rfl, hs⟩
  exact (Finset.card_le_card fun p hp => Finset.mem_product.2
    ⟨Finset.mem_range.2 (hs.is_bounded p hp).1, Finset.mem_range.2 (hs.is_bounded p hp).2⟩).trans_eq (by simp)
