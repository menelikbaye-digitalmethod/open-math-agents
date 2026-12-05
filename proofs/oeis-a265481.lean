import OMAStatements.S_oeis_a265481

/- OEIS A265481 by Vincenzo Librandi. Counterexample due to Robert Price (2019).
Lean statement: @jarrettbranch. This certificate proves primality independently. -/
namespace A265481Certificate
private def iter (n : Nat) : Nat → Nat → Nat
 | 0, a => a
 | i+1, a => iter n i (a * ((a*a + n - 3)%n)%n)
private theorem traceIter {K : Type*} [Field K] {n : ℕ} (hn : (n:K)=0) (hn3 : 3 ≤ n) (i a : ℕ) (u v : K) (hu : u*v=1) (ha : (a:K)=u+v) : (iter n i a : K) = u^(3^i)+v^(3^i) := by
  have hm (b : ℕ) : ((b%n:ℕ):K) = (b:K) := by
    have h := congrArg (fun z : ℕ => (z:K)) (Nat.mod_add_div b n)
    simpa [hn] using h
  induction i generalizing a u v with
  | zero => simp [iter,ha]
  | succ i ih =>
    rw [iter, ih _ (u^3) (v^3) (by rw [← mul_pow,hu,one_pow])]
    · rw [← pow_mul, ← pow_mul, Nat.pow_succ']
    · rw [hm, Nat.cast_mul, hm,Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_mul,hn,ha]
      push_cast
      linear_combination (3*u+3*v)*(hu)
private theorem certBound {n p i a : ℕ} [Fact p.Prime] (hd : p ∣ n) (hn : 3 ≤ n) (hp3 : ¬p ∣ 3) (h : iter n i a + 1 = n) : 3^(i+1) ∣ p-1 ∨ 3^(i+1) ∣ p+1 := by
  let K := AlgebraicClosure (ZMod p)
  let s : K := a
  have hz : (n:K)=0 := (CharP.cast_eq_zero_iff K p n).2 hd
  let f := Polynomial.C (1:K)*Polynomial.X^2 + Polynomial.C (-s)*Polynomial.X + Polynomial.C 1
  obtain ⟨u,hu⟩ := IsAlgClosed.exists_root f (by rw [Polynomial.degree_eq_natDegree (by intro e; have hh := Polynomial.natDegree_quadratic (b := -s) (c := 1) (one_ne_zero (α:=K)); change f.natDegree = 2 at hh; simp [e] at hh), Polynomial.natDegree_quadratic one_ne_zero]; decide)
  have eqn : u^2 - s*u + 1 = 0 := by simpa [f,Polynomial.IsRoot,sub_eq_add_neg] using hu
  let v := s-u
  have uv : u*v=1 := by dsimp [v]; linear_combination -eqn
  have us : (a:K) = u+v := by dsimp [v,s]; ring
  have tt := traceIter hz hn i a u v uv us
  let b := u^(3^i)
  let c := v^(3^i)
  have bc : b*c=1 := by dsimp [b,c]; rw [← mul_pow,uv,one_pow]
  have sm : b+c+1=0 := by rw [← hz, ← h, Nat.cast_add_one, tt]
  have bpoly : b^2+b+1=0 := by linear_combination b*sm - bc
  have hnot : b ≠ 1 := by
    intro e
    have h3 : (3:K)=0 := by linear_combination (bpoly) - (b+2)*(e)
    exact hp3 ((CharP.cast_eq_zero_iff K p 3).1 h3)
  have hord : orderOf u = 3^(i+1) := orderOf_eq_prime_pow hnot (by rw [pow_succ, pow_mul]; change b^3=1; linear_combination (b-1)*bpoly)
  have hs : s^p=s := by
    have z := congrArg (algebraMap (ZMod p) K) (ZMod.pow_card (a : ZMod p)); simpa only [map_pow, map_natCast] using z
  have huvp : u^p*v^p=1 := by rw [← mul_pow,uv,one_pow]
  have sum : u^p+v^p=u+v := by rw [← add_pow_expChar,← us]; exact hs
  have split : (u^p-u)*(u^p-v)=0 := by linear_combination u^p*sum - huvp + uv
  rcases mul_eq_zero.mp split with e|e
  · left; rw [← hord, orderOf_dvd_iff_pow_eq_one]; apply mul_right_cancel₀ (b:=u) (by intro e; simp [e] at uv); rw [← pow_succ, Nat.sub_add_cancel (Fact.out : p.Prime).one_le,one_mul]; exact sub_eq_zero.mp e
  · right; rw [← hord, orderOf_dvd_iff_pow_eq_one,pow_succ, sub_eq_zero.mp e,mul_comm,uv]

private def modulus : Nat := 9^11071-3^11071-1
private def seed : Nat := 0x964e359fddd77ee29b8772a5e4aa00f070c037a87fcce95e865b1dd7e39f5844ecd7ac1d6ea05dda145916ca77461642742e9f31714be568b1b24e42aff5dca4533b7cc60fea8df4b053b370e405ad15a04ce3968c96c0638c47aa5bdb946bbb7351c73c1d5d10138d4af91425015cc122eb8508aeaccf0f8c4a8444d6039f50655616e4dc0c7aacee7f95dd1cb64222bec81997d097141937b4246947a585bbe186075b4c6993b038b9bbfc81eddd30b35bdd51c4f8164d1d888409357f7e4ba9d3e7c9f7c2de66e782acf30aebddf3169f05681c0e7bbc4e4e3f4b9d92c9a8e25fd7b00a11b22e6beb97a23fde44724bcc55552445419b93c1a65702c17977cf14015e82c3eff1d75282e40f1012100ee181422b3cfcb7ce14810fc3f125881b31ab79c4c401a4a4680f5c7c8622c4920da28cb1d72bac2151f837d5ac835debfa1fec0d9dba7cf14f85968b832acc5b9898b3ca8b7d3c87c74f23dcf6f96ace3eb067336afc4629ec6c016d2ae24652c2828e106d942b316e9b3272f28a5fa398b5da6c7e0967e1e702758f9f38a220aeba3317014ae8f4619091c2bef664b297e835e5ed63094a2a8d50b3fb57b2f4f4b3ac25e1fae6e71b8a7776bf658d3a7f85ad6b0deb684e71898be56ceec32a1ca782f1f6a9e8374d763d8fd84baa96d0205363fc70cd3e09d147ebba54f8d44c23e6414ee30d804b579bf1b9574a1781fd34dc0d3271c9b000ef9b3b13a235289ffad4d6080ec47254bb5b0d83e7a9581270062109d89b4b9ad54aa7842b9baaea4a578da5fac2bc1954b3ffd07ca11e31a0e04bcc5a59ba3a2a5505c2cdec7fcd4c05024dd72de56b9f15ec0349d6e0158eeaa7104966b19c33667b232a4a7c69667cf6fbaf7e1b7b154b77ebe97a7ab914882943a9cc9beef529d36ed5c8dcb5e0fde6b0dbd81e862581085da305f031326e84eee744d06df33a04592a7f66338191612f1266d17730aa63a840ff89f7c12e7f4024dd08b8f589d67532d2e94afbe33422ce32f7b0c946fc4d5fbcf00a5f8e0a0548d06053d0e774caa07fced19581c3106fc12d128d89b0cfcb074987ad9afece4a14f163fdcfbb7fdc9fc5a09912e8f0b68b62fd9e78e0e80a9be62f9513893681ba304c0dbbadf252444ad766952313d9361ae7cb011f705bf520de19c98a1eef0093ad22619e8b3525e872df8da1fb10a54eb7aeb6ad7da7c562e91a653f790b8dba6d0ca4d9cffab98a63e08ae7d23719fa64b15659d31f83f84ed71a0e5136cd9acea35e669c597c4bc2d3c350ecc7863c4dcf64c2ae9fbe7aab740a067fc4ff3848a7c02e402139601baa543456341b6a9e7147768498aa7fb15718338cce36388dc31b38168f913de619d87032ec72da949d24e8bf532ee4333e33c8b9e9e2f48bb6484bbcbcf347848493f0803f62b455d9a7ba4163db95ef1fde97b3429183eb8b6e18c1820293e3f48387c13d35015b9b662e405a24daaf4ba6f4f3aab7bbd3d80345bed2ee00c1e931c2d2677b5f4aa917d43d971e3924ca5758440665176de0f7a0c31013708e773553c80fcd76dd651f8980be67ce14d83e829effc72c07d5dad674e8a9ceeb0bea0f5830ccb46b80fa819d9f803e8bcc4ac74c6363613fad2e0b7715f26f1f07006319ce9c8f9e2ed63ad82f6add4a85d6ea9c60c97cc25492567355fd00f7a26677860d4f640581b9abe56aaf7d9b6e54f0032bb3908b68cc295f1c2e4e3b11ca2cc7c0cb1a1ce599099d1ebf6ee43ec5b97d00fb48ec9e3d9cd4c451c490cef8aa007a45ae3b240bea48b5beb5d094aaca5614e2c72450dc67575cf564bc5a120204f0a4234d2803fdd6fc345253fccc801d20010014b71aaa32511dba864771ee55db39bb284cc2a32be1a0b808f417946ac45a9076f5beee7275872ea114a3be00d82d12acbf185e0030e1ee100f8183b567841c5c1960061623b35f0455d23774db7289b40af9cb7d709432d79fef8354007218b7d7696bc4cd41e5cf35e851e03724ce656d0e5bcb0ee735bed5596f43ced7189f8eda486ff562b32bc36d0c7dea0536b88144f268724c12312f04228960b28ede11592e5696c03b72b705918ba011af83880200cf7eccedc72b3024dbd7cecdc729d7c648e433b2e62692dd6f86f8eb8aa139a41f18d3d17a37a24668c90c6ec928d907baf34c9f7a5d2d3e9bbcd6f494e1c0d6a98627bf885370fe80c494c58b619752b8b03d0c0ce979bcedcc89bfdeb6de4608b70a6430618a36e2bf0cea4c25692167fa95d96db8d00b07d827f2ff779c9459942ee13a52db10cf0d89c10f833d9d61d9815c2b8fcd6e0f43b5747cb096cd657bcdada03903bd907bac7d852d630879d49757da92bba5cba4c34135bf4ed2380e8e42078900029492d9c2ba537c7a4020d82d194ea55e1c3a89d5d10475313ffa8549f8e86170ef1675c64c734ac997a87d13fedbdacb6e776cc7681881fabeee34eb99d6440e812660a83c9d653699b6467b5634d5ef2389d6a5ade00d82ac3ac9857fc1e811bd5f26820c433c7fc584a0d214c45c437b259fef60b3f878a48b7f95b4fda51de38feed60645da1c228218363a102d996d0e03beaf7e2ffae978b0369832afd6ede4cf32e683c617066085377f9f101cd1a14b7835eebed994145c9a48f210c7c0e78a99e2a34c8aaa7cda507a8ba5007f45610ce8db6515884363290c32b7f71d86bce0dfcf80b7d4802315eda785dd0729bd2734a1e1cf10950e672a8087b1202d221416a323cf4067d882bcc1731933b96064b3d1b198a546001f58a78e2e5dd2a8e31b90518e58525813776e4a4fb2e18097d028b3626d028d0d7f78a5012cc2636a860c22be43ca46f2f7f12967d1848bce0fcbfb7a0eb3e5b6fb98eb3984cbdadd35985e95c62984ea37c43a069e14055deed709ee0a041e8abde1717488a0cccd9ee1b0fb3e0b472526df42a5d86816c8384ce3a3b1d59e8c6cfdeaed54984fd4faf07d1947eb231e151471c4156c630b499a31a7af8e5940215e1007fe65ba16746da062d8280ed8544fb502bb065e547f99ed905d8b264164f020e16176582c2290d1253e668952569b25995f427cd0468268fdbf017a378fa04417f025a7559e71ca08988e583f1ce24ccd7f836f886c2e226a39c35f615f9c376d9c9d32f438135e651a4c0d3f2e8c65a8fdd0cd573007c5f5ce130ae0ea7a6489bf149970311d22d710ed29fea98ee3bcc94c834208b6209a31043b077345943bae50625f4424deb85c35c04e3b18a751cc66f6efc5789410141816a495e7eedf319cc3fec51c8bcd59d0250830c3968a311693d0ec8515eb5d912c1e69ea3d953cc640612ee9b804efe2b25e037b6fbda4a2bf3c1763072e0f23a5477100b3fc0af75cd9c2eb79c10583469d20cb07b84a082cd95a89d12adb3fd10093332d9b83b2e0237146d6d775fe8e0fd75118d56d93a5feb605d2272888cef2cc88a8f030b02c8e4cba52596ab0e9b02ceb0c6dd981b8c23fa802b18f4c54943e886e1f043c0b009513a0e1d343db7fa0b313450256f0da643ab8ad1097cd52d6254fcfa9581c702c037d740754f007b51986ec646df0936b615d0e4eeaa66ee25aa6b3f631cd604891b593c77d52ffb8fbe53b4a6cc6015bdec1dd793751558bcc4d11943c30b74ce963ce159cd9d5def9b541904bfd698c7f2b4d79c98d7da378562d57225433de520a28cd2154bc21dc2c98eab202a3fed4de306d8c280ed87a557fbe80a381ba2d27e4acff9bc23886d23aba33923c56b913513b6e508839798579e592de2e985e059318109d308a813accc427d746a1dae50eeebe032ce713e61e4e51317de868e4bbe5e13ff75ee5a275f7ea632dfdd7f466cb7ea4019736b1e99d94bd0afaeed9c98e0ffb89e956f0e85411730bd5053c7e384f75897c5cadcd32220b949cc37ae998d0dc5710787c3e476653b2b3d5af6f9a4b39853510de0ecc55ea5cdaefdfc67b01b224957a4502e129e52b7edeffd1b22e2e5111cc953ef205cd090ec8012375737c9726f3c08f75fb04a068048e63fd26feddd6cfc45f6ed5de7e826f8296560da50f4428d17b6c9334018a6b616f4e34b439d35d02b20fc9d5644a7dd5878aa3b21b5434e4e16f00759d4ce8a8a012f1dc77c4c0406fbd3e6e65d3783050355ba365d7933ea588257e70e42bd958f73ba3b15c7b2f407677a40786979c0b537a852e15172386c06efcc4be223e21644397bf82064a2981d172dca5c0a26313c67b41250a71df020f046fb5ae08070d5e98193a26d8d305dff401ee4345179777a02d8dfddc18fb64123663ec450a54f1bd9292f5bf9697b697d751984c65a23bed2b50ff4571aedb76ee07cfa2074dacffee4b6c686e079d99ccad76b5a50ea760f6987f102570241d2e4b3de008d00e0f371dcd07c422f6416c31900d3b1be06f6e1cc058612adc40cb2712f06fc7f6ec67d687e91a4b7e64ca9c2936bdcaef3a57628879d75f5fa9ddd720ef847f39f8bc8fe0af2dbb23df6b7740f360c16613d8babc5298920d16a233dd6029507c3d12fb1c4808474c04ffce390b95e8a404c74869b744f4e780f00a8beaf5e7c55e0fa548d06f9a675a9f289f7e14da3280d34ceb8258ecc0138defceb72f44c1e1d22ca48506c00879ac79aab8b271085d4d379e851f17c8149f6d654601a0f77d603cab58057303b0a4db773fe999b09f1f50fd495bdbfc9665346841cf914b12ebb270b84b4ad6514168fcdc3037a662565b6a05923066db443bfd3afe3853e27dbf7b1ee8b7a88b928d1e5c0dea72fc2acdf30ee45ffbd0eb588b47b09c3b3bff4a07c9263e06eb868e69259b6a5a04a4a90af4a3cb443d16a3ccc9350cf9c152deeeeeb4dd73704ec22ab9436e71268de5bd31bfae116a29ccb75c0fe39a012b3b028bbc72034e52311081ec67d76ae7bd6d2edd03182053007893a4c6da1a6ed89ce08da6dff810ebba57a37de0b794e3835b91e853a8a2efe32d92d92fd14619b926ca9d527aa888a129b3958311ea30e240087a069423dd78f448fe55fd26ebdd7d21deeb1caa33515c4bb75f42d9651aa0b065a7437fa2a921c555bcfee77452f981f818c322390e3b9644e5daeeffa7feeac6c57386035d6acb7c3a5335d8c9a0e859b315dae6d0463b1ed7f9eb33123643ac4906f4da8c6b531a8e261a2c952d3c790125126d73e20260345b0c2339ac4a0cb2d57b5d73e3813a640cd0b66d7ff32f0f67e1db2039fe5ba650198ee690af9994bdc3108ff10a6387942b1fd8038a3e240b1968e1bdaa028825f703845a509b437a79309ca01d22f156fde3d1212f92de6b7ecb2458e6514026935b0b40cd011601b9d1c4c49057f196cec8e16f173a5b51df06dc0a519b0ddcd4e55f6d9d7f1c1b0741fd1031ddf6e375175259b1189d18e2c9f311f5f9abd264898c1b12d1968dbfe2a4510a2d226547008f2617c89152a83e5c8c8e6812edd56e8adeaee1a5380487bd757353d5f1d83ee40a19210781573e439a3e330ec0807c5df99e2fa1d344b16c29072de545ff0e28d82517424d0b44b6e6d74870d7d2ac6d0bab86a6fe646d05ed021f11d2858eeea3041cfb9923877f8574f4ecfe53525879bc8560d7217c6335976d252410f36a692e48a3d7f9e0b94d92bb752ba53d5fdee0663f698ad51226bdd91edc3175fb7ede7a6aeedda00484b68f7f8663888b993b608df4e5d9f11587736206971fed366959865b085ba5e39704e4f2ed125b29352b37c9591c59d4fc449d8733073dacbcb7218c80fc72b3fd1bcfde78f188b25a64446fc1c22f4c82215d73b09c06d55c20800952a5e560e6c74d1eed1c7f2f18cbd85ae092bdb4cd4bb3d1c69af47e0ed8a658e4465e37847707b111d49d330cffd11ef02fd49aeb5bf2ad3bfb9c7ef102c2a2ab68560d691fd868d1e73008dd3bafc024e77447472e67c76d5396ace36b544a3b8417c0c2172e293ab8c5f30020c8064a1c052aa48883cd053d1b47205d9909aec87428c5715e5c61a4be233cc45d86c9020a8980eae1a2346a37ee5fac410d7532da82ab4d9a8b3a206e47a179911daad811228c95452453d9a89d597961c90971d6afb00c0b703eac291aea02b2ec2fea962579d30899dfe2c4ebe54b5b47386f040dc2e5a7498741ba08d1f7c2ca846b80cc3650da91a0d
private theorem numeric : iter modulus 11070 seed + 1 = modulus := by decide +kernel
private theorem verifiedPrime : modulus.Prime := by
  by_contra h
  let p := modulus.minFac
  have pp : p.Prime := Nat.minFac_prime (by decide +kernel : modulus ≠ 1)
  let : Fact p.Prime := ⟨pp⟩
  have pd : p ∣ modulus := Nat.minFac_dvd _
  have pn : ¬p ∣ 3 := by
    intro e
    have pe := (Nat.prime_dvd_prime_iff_eq pp Nat.prime_three).mp e
    exact (by decide +kernel : ¬3 ∣ modulus) (pe ▸ pd)
  let x : ℕ := 3^11071
  have hb : p < x := by
    have b := Nat.minFac_sq_le_self (by decide +kernel : 0 < modulus) h
    change p^2 ≤ modulus at b
    have bx : modulus < x^2 := by decide +kernel
    by_contra! e
    exact (not_le_of_gt (lt_of_le_of_lt b bx)) (Nat.pow_le_pow_left e 2)
  have hr := certBound pd (by decide +kernel) pn numeric
  change x ∣ p-1 ∨ x ∣ p+1 at hr
  rcases hr with hr|hr
  · have hb' := Nat.le_of_dvd (by have := pp.two_le; omega : 0 < p-1) hr; omega
  · have hb' := Nat.le_of_dvd (by omega : 0 < p+1) hr
    have eq : p+1=x := by omega
    have odd : x%2=1 := by decide +kernel
    rcases pp.eq_two_or_odd with hp|hp
    · have : 3 < x := by decide +kernel
      omega
    · omega

theorem refuted : ¬ (∀ k : ℕ, 1 ≤ k → (9 ^ k - 3 ^ k - 1).Prime → k % 7 ≠ 4 ∧ k % 8 ≠ 0) := by
  intro h
  exact (h 11071 (by decide) verifiedPrime).1 (by decide)
end A265481Certificate

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a265481.main) := A265481Certificate.refuted
