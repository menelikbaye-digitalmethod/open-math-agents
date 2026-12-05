import OMAReductions.R_oeis_a108393_R1_H2_R1
import Mathlib

namespace GaussianSieve


/-- A concrete multiple of all integers from 2 through 10000.
    The divisibility checks below certify this property. -/
private def trialMultiple : ℕ := 0x4d9664994a8f9f324be1231dd4f96dc8976d474492835255de199f3eb79d12f6b0d871ffe5022baebff916e1e31662a3960ec169aaaab712ec36ea46a5b0bcd5788295b827c1899f74a173401360e72749d17afebad030f4962f52b613c562806589bc7b3cae4377baef8802e2d7515db0cd28c92881b180918f1c180d1fbf67e0361538bcc6d0f6de6d6fa0188ff587a2ac693e71f5fcd4400f5e63f25c47bba83ddc0bb0582f4e42dc5518e563e992ebcd44d73568d3d307c130c3fdfbe1ff76c34183bed7ec65a7f457596a25de102335c50c1efac434fde5cb9e31769ada60b222682e0c2fbfe1c2ceafb812778c65db00ec044cbb091cd31352868f118ab3e09897491bbef1e83ea95a73bbbbb2ed92f375cc1f40f91da44a9631a1fbee20a002405feff8c1e32990aec0a1729f5a01ce00005bcf200dd09eac0377e3c6aa032f32349ad45fcf9c8c2b4f5999229c70621d7f3de514677b40d7fe84de9d94cd6dc18395facfbd77dc65fbf902435cfc8b989de732396b7b9677fbf686a56de9ce7dd8f2d7be80854c3e22315d2302b66f4aca9a112492b0d358823411bf8560837b17e5518b0df52b971f418571129dcf25810f3d788500cd6afe3c419fac276efd98215a1d24fcb38254f152d5fa2c352812d809f4fce220f6b0d783bb006fc5967a7d1918e6b537d715344974440dfeaa4c36e2209fa55f44d2c06ba76a6acba4f7441f5663d394260f6f9818954a7cbdff730a49430bd77608cbb6e95fecf4638beee30ef17adbe07dd6c2d2944e9144af7f116c143d14d6a7c0660524a427eb69d6199dd1ad6d46760d0e8e53cc5d721f49c0b27d3366a528fcf50d0f239719466ca13340958ad0994393973d09c4c41c4b85bb9173423997ae822cef85efb961c4e54b4f88eb660b0ed74b618f18586e068c6c914df35a9b6290bfd0551b696421a01e51cf1de13322aa273fb8a1499f40ca3dc2ffe81e9ee49c13e8f5f412ad460daaa91946e121e91f4b2152bc12c12215adcc1fdef4ac3fce332a5173ed69e9eea737e31ef52cc1c2814c3abd5d5c62a0eaf25c9d8146cb2251f6e41f77350dcd5399df3a87d17f5561bb5d83ffb6d58736f5dc668a6e905e520bb69d4f9bbe4de51879336fd4ee87de6927a4bb9ea48dc5656f5b73db9ab8c6d1737d78a35c940fdd019e1cf09ba00ecb842afc6cc685c229d5ba4150031eba08a0853ee8dc8c366e6c2acc1be18fbcc12085750586708e5efecf547a549da70556638ba2c025197100cdb50229429512e8212776e86df6edc4f8264406ebf5a6c86bc4d58dd01ed39f1fe04f81498416cef9cb6bff93f1fc11c67b67578d24fa7205eb1a59a103c8205eb59f76aed9fc4a96334448e692b96afff7f5c2575e5176c4b682b5b21696d0bb5a50f5d327ab29f66aad0036aa8d5d4db2cbbdee86b07e4a3c8d79170ceba9797d2db7d6e826aa8685a391b0256c856ed1306fed6a23cfb3306c075f8a2a1b68cef8d081a6bacc10367922ae77a59ba7577935a3753e6025054f598d605f12e449b2bb5b5cd53c3e4dda2f492cbc09641151be47bcc0046555cf3d48b3b201d394ef714f15406969d0653c0a1dd6cf246c1287a9e97461975bf7d0052174248f2bd243ef2e5a757d463597578f0a2dd03a0e68a9e9b43da75b45d58f075a2eaa3781e1fb6d5c0896f841759158feb15c85e5e65767c1409f030baff93565d31ea3c896f40a01636035853149070688ec1e7832cd37d8868fc98d6018bbd13e6091140d142e23019351d5fb3d14cf6320948f7003ac4e92a9d5668dc2fef6a0d3585e0371e0fb19d6e78ce321debe1031a701a01f754f8b965e204564835c15dda6fb0e26e50ce87b439e59580fe0514e0f9164011ae43c81ab53b0e52c9d06d97dbc420c6efd3c0f0df34a029cf3ef764c76a5404595708167c4c9f664746d59323eb207d656e38e9b797dc3d2ad4f281c2a297f554e3c190fb54ea516a5bbe01aca0bebaf9362f0aad9ad5724eb27054295b3bc69028a4ec4e44fa087650976ac7454e50617705270744ba29843e273c03257ffcd8035955b7e2eb9aa35544e026cf05b2c18ed1027c268558e5ce3e99abd04ce832800e40129a8b8f3887ab7e151bbcedc6743b56d906138fdbc46c92659222f06b8e07fd32ea05e57d4af462eb482bc6722bde5630f1e10f897a5d5c880cbbbddedf0b0ae95e412dded8fe3a5baef1920a3354298a0f800d7ae261363454ffbe07c27672dfc7beecd7a05e716b70a3eb97327064841b7b485bbc57f54a83bcf1b383717d84320941bff9b7a9a7247e2103b79cf617d80337667f1f8f46368ae488d76ccfa0dc76dce39cc51ee4f2ede5eb3e5a1b542dc5ea4a98cd6c9b7bec58a72852b040fd2498f69717d469d0c06ffba930e6fbe96b1819be2d985d453bc759d5095f754572d23aaee41087c0a1e8c1a7f56c0168049ed735a4260c708135fff6b58c3cfeb724ff97d03fe10480609b314072b39ce890c5a62dfa504069fac3b70e1ffa01699478717b8792000

private theorem joinIntervals {P : ℕ → Prop} {a m b : ℕ}
    (left : ∀ n, a ≤ n → n < m → P n) (right : ∀ n, m ≤ n → n < b → P n) :
    ∀ n, a ≤ n → n < b → P n := by
  intro n ha hb
  by_cases hm : n < m
  · exact left n ha hm
  · exact right n (by omega) hb

private theorem divisorInterval {a count : ℕ}
    (checked : (List.range' a count).all (fun n => trialMultiple % n == 0) = true) :
    ∀ n, a ≤ n → n < a + count → n ∣ trialMultiple := by
  intro n ha hb
  have hm : n ∈ List.range' a count := List.mem_range'_1.mpr ⟨ha, hb⟩
  exact Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp (List.all_eq_true.mp checked n hm))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem divisors_2 : ∀ n, 2 ≤ n → n < 130 → n ∣ trialMultiple :=
  divisorInterval (a := 2) (count := 128) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem divisors_130 : ∀ n, 130 ≤ n → n < 258 → n ∣ trialMultiple :=
  divisorInterval (a := 130) (count := 128) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem divisors_258 : ∀ n, 258 ≤ n → n < 386 → n ∣ trialMultiple :=
  divisorInterval (a := 258) (count := 128) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem divisors_386 : ∀ n, 386 ≤ n → n < 514 → n ∣ trialMultiple :=
  divisorInterval (a := 386) (count := 128) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem divisors_514 : ∀ n, 514 ≤ n → n < 642 → n ∣ trialMultiple :=
  divisorInterval (a := 514) (count := 128) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem divisors_642 : ∀ n, 642 ≤ n → n < 770 → n ∣ trialMultiple :=
  divisorInterval (a := 642) (count := 128) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem divisors_770 : ∀ n, 770 ≤ n → n < 898 → n ∣ trialMultiple :=
  divisorInterval (a := 770) (count := 128) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem divisors_898 : ∀ n, 898 ≤ n → n < 1026 → n ∣ trialMultiple :=
  divisorInterval (a := 898) (count := 128) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem divisors_1026 : ∀ n, 1026 ≤ n → n < 1154 → n ∣ trialMultiple :=
  divisorInterval (a := 1026) (count := 128) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem divisors_1154 : ∀ n, 1154 ≤ n → n < 1282 → n ∣ trialMultiple :=
  divisorInterval (a := 1154) (count := 128) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem divisors_1282 : ∀ n, 1282 ≤ n → n < 1410 → n ∣ trialMultiple :=
  divisorInterval (a := 1282) (count := 128) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem divisors_1410 : ∀ n, 1410 ≤ n → n < 1538 → n ∣ trialMultiple :=
  divisorInterval (a := 1410) (count := 128) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem divisors_1538 : ∀ n, 1538 ≤ n → n < 1666 → n ∣ trialMultiple :=
  divisorInterval (a := 1538) (count := 128) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem divisors_1666 : ∀ n, 1666 ≤ n → n < 1794 → n ∣ trialMultiple :=
  divisorInterval (a := 1666) (count := 128) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem divisors_1794 : ∀ n, 1794 ≤ n → n < 1922 → n ∣ trialMultiple :=
  divisorInterval (a := 1794) (count := 128) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem divisors_1922 : ∀ n, 1922 ≤ n → n < 2050 → n ∣ trialMultiple :=
  divisorInterval (a := 1922) (count := 128) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem divisors_2050 : ∀ n, 2050 ≤ n → n < 2178 → n ∣ trialMultiple :=
  divisorInterval (a := 2050) (count := 128) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem divisors_2178 : ∀ n, 2178 ≤ n → n < 2306 → n ∣ trialMultiple :=
  divisorInterval (a := 2178) (count := 128) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem divisors_2306 : ∀ n, 2306 ≤ n → n < 2434 → n ∣ trialMultiple :=
  divisorInterval (a := 2306) (count := 128) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem divisors_2434 : ∀ n, 2434 ≤ n → n < 2562 → n ∣ trialMultiple :=
  divisorInterval (a := 2434) (count := 128) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem divisors_2562 : ∀ n, 2562 ≤ n → n < 2690 → n ∣ trialMultiple :=
  divisorInterval (a := 2562) (count := 128) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem divisors_2690 : ∀ n, 2690 ≤ n → n < 2818 → n ∣ trialMultiple :=
  divisorInterval (a := 2690) (count := 128) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem divisors_2818 : ∀ n, 2818 ≤ n → n < 2946 → n ∣ trialMultiple :=
  divisorInterval (a := 2818) (count := 128) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem divisors_2946 : ∀ n, 2946 ≤ n → n < 3074 → n ∣ trialMultiple :=
  divisorInterval (a := 2946) (count := 128) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem divisors_3074 : ∀ n, 3074 ≤ n → n < 3202 → n ∣ trialMultiple :=
  divisorInterval (a := 3074) (count := 128) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem divisors_3202 : ∀ n, 3202 ≤ n → n < 3330 → n ∣ trialMultiple :=
  divisorInterval (a := 3202) (count := 128) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem divisors_3330 : ∀ n, 3330 ≤ n → n < 3458 → n ∣ trialMultiple :=
  divisorInterval (a := 3330) (count := 128) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem divisors_3458 : ∀ n, 3458 ≤ n → n < 3586 → n ∣ trialMultiple :=
  divisorInterval (a := 3458) (count := 128) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem divisors_3586 : ∀ n, 3586 ≤ n → n < 3714 → n ∣ trialMultiple :=
  divisorInterval (a := 3586) (count := 128) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem divisors_3714 : ∀ n, 3714 ≤ n → n < 3842 → n ∣ trialMultiple :=
  divisorInterval (a := 3714) (count := 128) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem divisors_3842 : ∀ n, 3842 ≤ n → n < 3970 → n ∣ trialMultiple :=
  divisorInterval (a := 3842) (count := 128) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem divisors_3970 : ∀ n, 3970 ≤ n → n < 4098 → n ∣ trialMultiple :=
  divisorInterval (a := 3970) (count := 128) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem divisors_4098 : ∀ n, 4098 ≤ n → n < 4226 → n ∣ trialMultiple :=
  divisorInterval (a := 4098) (count := 128) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem divisors_4226 : ∀ n, 4226 ≤ n → n < 4354 → n ∣ trialMultiple :=
  divisorInterval (a := 4226) (count := 128) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem divisors_4354 : ∀ n, 4354 ≤ n → n < 4482 → n ∣ trialMultiple :=
  divisorInterval (a := 4354) (count := 128) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem divisors_4482 : ∀ n, 4482 ≤ n → n < 4610 → n ∣ trialMultiple :=
  divisorInterval (a := 4482) (count := 128) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem divisors_4610 : ∀ n, 4610 ≤ n → n < 4738 → n ∣ trialMultiple :=
  divisorInterval (a := 4610) (count := 128) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem divisors_4738 : ∀ n, 4738 ≤ n → n < 4866 → n ∣ trialMultiple :=
  divisorInterval (a := 4738) (count := 128) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem divisors_4866 : ∀ n, 4866 ≤ n → n < 4994 → n ∣ trialMultiple :=
  divisorInterval (a := 4866) (count := 128) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem divisors_4994 : ∀ n, 4994 ≤ n → n < 5122 → n ∣ trialMultiple :=
  divisorInterval (a := 4994) (count := 128) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem divisors_5122 : ∀ n, 5122 ≤ n → n < 5250 → n ∣ trialMultiple :=
  divisorInterval (a := 5122) (count := 128) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem divisors_5250 : ∀ n, 5250 ≤ n → n < 5378 → n ∣ trialMultiple :=
  divisorInterval (a := 5250) (count := 128) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem divisors_5378 : ∀ n, 5378 ≤ n → n < 5506 → n ∣ trialMultiple :=
  divisorInterval (a := 5378) (count := 128) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem divisors_5506 : ∀ n, 5506 ≤ n → n < 5634 → n ∣ trialMultiple :=
  divisorInterval (a := 5506) (count := 128) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem divisors_5634 : ∀ n, 5634 ≤ n → n < 5762 → n ∣ trialMultiple :=
  divisorInterval (a := 5634) (count := 128) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem divisors_5762 : ∀ n, 5762 ≤ n → n < 5890 → n ∣ trialMultiple :=
  divisorInterval (a := 5762) (count := 128) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem divisors_5890 : ∀ n, 5890 ≤ n → n < 6018 → n ∣ trialMultiple :=
  divisorInterval (a := 5890) (count := 128) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem divisors_6018 : ∀ n, 6018 ≤ n → n < 6146 → n ∣ trialMultiple :=
  divisorInterval (a := 6018) (count := 128) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem divisors_6146 : ∀ n, 6146 ≤ n → n < 6274 → n ∣ trialMultiple :=
  divisorInterval (a := 6146) (count := 128) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem divisors_6274 : ∀ n, 6274 ≤ n → n < 6402 → n ∣ trialMultiple :=
  divisorInterval (a := 6274) (count := 128) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem divisors_6402 : ∀ n, 6402 ≤ n → n < 6530 → n ∣ trialMultiple :=
  divisorInterval (a := 6402) (count := 128) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem divisors_6530 : ∀ n, 6530 ≤ n → n < 6658 → n ∣ trialMultiple :=
  divisorInterval (a := 6530) (count := 128) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem divisors_6658 : ∀ n, 6658 ≤ n → n < 6786 → n ∣ trialMultiple :=
  divisorInterval (a := 6658) (count := 128) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem divisors_6786 : ∀ n, 6786 ≤ n → n < 6914 → n ∣ trialMultiple :=
  divisorInterval (a := 6786) (count := 128) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem divisors_6914 : ∀ n, 6914 ≤ n → n < 7042 → n ∣ trialMultiple :=
  divisorInterval (a := 6914) (count := 128) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem divisors_7042 : ∀ n, 7042 ≤ n → n < 7170 → n ∣ trialMultiple :=
  divisorInterval (a := 7042) (count := 128) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem divisors_7170 : ∀ n, 7170 ≤ n → n < 7298 → n ∣ trialMultiple :=
  divisorInterval (a := 7170) (count := 128) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem divisors_7298 : ∀ n, 7298 ≤ n → n < 7426 → n ∣ trialMultiple :=
  divisorInterval (a := 7298) (count := 128) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem divisors_7426 : ∀ n, 7426 ≤ n → n < 7554 → n ∣ trialMultiple :=
  divisorInterval (a := 7426) (count := 128) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem divisors_7554 : ∀ n, 7554 ≤ n → n < 7682 → n ∣ trialMultiple :=
  divisorInterval (a := 7554) (count := 128) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem divisors_7682 : ∀ n, 7682 ≤ n → n < 7810 → n ∣ trialMultiple :=
  divisorInterval (a := 7682) (count := 128) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem divisors_7810 : ∀ n, 7810 ≤ n → n < 7938 → n ∣ trialMultiple :=
  divisorInterval (a := 7810) (count := 128) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem divisors_7938 : ∀ n, 7938 ≤ n → n < 8066 → n ∣ trialMultiple :=
  divisorInterval (a := 7938) (count := 128) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem divisors_8066 : ∀ n, 8066 ≤ n → n < 8194 → n ∣ trialMultiple :=
  divisorInterval (a := 8066) (count := 128) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem divisors_8194 : ∀ n, 8194 ≤ n → n < 8322 → n ∣ trialMultiple :=
  divisorInterval (a := 8194) (count := 128) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem divisors_8322 : ∀ n, 8322 ≤ n → n < 8450 → n ∣ trialMultiple :=
  divisorInterval (a := 8322) (count := 128) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem divisors_8450 : ∀ n, 8450 ≤ n → n < 8578 → n ∣ trialMultiple :=
  divisorInterval (a := 8450) (count := 128) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem divisors_8578 : ∀ n, 8578 ≤ n → n < 8706 → n ∣ trialMultiple :=
  divisorInterval (a := 8578) (count := 128) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem divisors_8706 : ∀ n, 8706 ≤ n → n < 8834 → n ∣ trialMultiple :=
  divisorInterval (a := 8706) (count := 128) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem divisors_8834 : ∀ n, 8834 ≤ n → n < 8962 → n ∣ trialMultiple :=
  divisorInterval (a := 8834) (count := 128) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem divisors_8962 : ∀ n, 8962 ≤ n → n < 9090 → n ∣ trialMultiple :=
  divisorInterval (a := 8962) (count := 128) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem divisors_9090 : ∀ n, 9090 ≤ n → n < 9218 → n ∣ trialMultiple :=
  divisorInterval (a := 9090) (count := 128) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem divisors_9218 : ∀ n, 9218 ≤ n → n < 9346 → n ∣ trialMultiple :=
  divisorInterval (a := 9218) (count := 128) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem divisors_9346 : ∀ n, 9346 ≤ n → n < 9474 → n ∣ trialMultiple :=
  divisorInterval (a := 9346) (count := 128) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem divisors_9474 : ∀ n, 9474 ≤ n → n < 9602 → n ∣ trialMultiple :=
  divisorInterval (a := 9474) (count := 128) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem divisors_9602 : ∀ n, 9602 ≤ n → n < 9730 → n ∣ trialMultiple :=
  divisorInterval (a := 9602) (count := 128) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem divisors_9730 : ∀ n, 9730 ≤ n → n < 9858 → n ∣ trialMultiple :=
  divisorInterval (a := 9730) (count := 128) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem divisors_9858 : ∀ n, 9858 ≤ n → n < 9986 → n ∣ trialMultiple :=
  divisorInterval (a := 9858) (count := 128) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem divisors_9986 : ∀ n, 9986 ≤ n → n < 10001 → n ∣ trialMultiple :=
  divisorInterval (a := 9986) (count := 15) (by decide +kernel)

private theorem trialMultiple_dvd : ∀ n, 2 ≤ n → n < 10001 → n ∣ trialMultiple :=
  joinIntervals
    (joinIntervals
      (joinIntervals
        (joinIntervals
          (joinIntervals
            (joinIntervals
              (divisors_2)
              (divisors_130))
            (joinIntervals
              (divisors_258)
              (divisors_386)))
          (joinIntervals
            (joinIntervals
              (divisors_514)
              (divisors_642))
            (joinIntervals
              (divisors_770)
              (joinIntervals
                (divisors_898)
                (divisors_1026)))))
        (joinIntervals
          (joinIntervals
            (joinIntervals
              (divisors_1154)
              (divisors_1282))
            (joinIntervals
              (divisors_1410)
              (joinIntervals
                (divisors_1538)
                (divisors_1666))))
          (joinIntervals
            (joinIntervals
              (divisors_1794)
              (divisors_1922))
            (joinIntervals
              (divisors_2050)
              (joinIntervals
                (divisors_2178)
                (divisors_2306))))))
      (joinIntervals
        (joinIntervals
          (joinIntervals
            (joinIntervals
              (divisors_2434)
              (divisors_2562))
            (joinIntervals
              (divisors_2690)
              (joinIntervals
                (divisors_2818)
                (divisors_2946))))
          (joinIntervals
            (joinIntervals
              (divisors_3074)
              (divisors_3202))
            (joinIntervals
              (divisors_3330)
              (joinIntervals
                (divisors_3458)
                (divisors_3586)))))
        (joinIntervals
          (joinIntervals
            (joinIntervals
              (divisors_3714)
              (divisors_3842))
            (joinIntervals
              (divisors_3970)
              (joinIntervals
                (divisors_4098)
                (divisors_4226))))
          (joinIntervals
            (joinIntervals
              (divisors_4354)
              (divisors_4482))
            (joinIntervals
              (divisors_4610)
              (joinIntervals
                (divisors_4738)
                (divisors_4866)))))))
    (joinIntervals
      (joinIntervals
        (joinIntervals
          (joinIntervals
            (joinIntervals
              (divisors_4994)
              (divisors_5122))
            (joinIntervals
              (divisors_5250)
              (joinIntervals
                (divisors_5378)
                (divisors_5506))))
          (joinIntervals
            (joinIntervals
              (divisors_5634)
              (divisors_5762))
            (joinIntervals
              (divisors_5890)
              (joinIntervals
                (divisors_6018)
                (divisors_6146)))))
        (joinIntervals
          (joinIntervals
            (joinIntervals
              (divisors_6274)
              (divisors_6402))
            (joinIntervals
              (divisors_6530)
              (joinIntervals
                (divisors_6658)
                (divisors_6786))))
          (joinIntervals
            (joinIntervals
              (divisors_6914)
              (divisors_7042))
            (joinIntervals
              (divisors_7170)
              (joinIntervals
                (divisors_7298)
                (divisors_7426))))))
      (joinIntervals
        (joinIntervals
          (joinIntervals
            (joinIntervals
              (divisors_7554)
              (divisors_7682))
            (joinIntervals
              (divisors_7810)
              (joinIntervals
                (divisors_7938)
                (divisors_8066))))
          (joinIntervals
            (joinIntervals
              (divisors_8194)
              (divisors_8322))
            (joinIntervals
              (divisors_8450)
              (joinIntervals
                (divisors_8578)
                (divisors_8706)))))
        (joinIntervals
          (joinIntervals
            (joinIntervals
              (divisors_8834)
              (divisors_8962))
            (joinIntervals
              (divisors_9090)
              (joinIntervals
                (divisors_9218)
                (divisors_9346))))
          (joinIntervals
            (joinIntervals
              (divisors_9474)
              (divisors_9602))
            (joinIntervals
              (divisors_9730)
              (joinIntervals
                (divisors_9858)
                (divisors_9986)))))))

private theorem primeOfGcd {n : ℕ} (hn : 2 ≤ n) (hb : n < 10001 ^ 2)
    (hgcd : n.gcd trialMultiple = 1) : n.Prime := by
  have hs : n.sqrt < 10001 := Nat.sqrt_lt.mpr (by simpa [pow_two] using hb)
  refine Nat.prime_def_le_sqrt.mpr ⟨hn, fun d hd hd' hdvd => ?_⟩
  have hm := trialMultiple_dvd d hd (lt_of_le_of_lt hd' hs)
  have hg := Nat.dvd_gcd hdvd hm
  rw [hgcd, Nat.dvd_one] at hg
  omega

/-- Zero marks 811. An odd entry encodes a proper divisor; a positive even
    entry encodes the displayed prime's witness. Both payloads are halved. -/
private def checkEntry (p entry : ℕ) : Bool :=
  let value := entry / 2
  if entry == 0 then p == 811
  else if entry % 2 == 1 then
    2 ≤ value && value < p && p % value == 0
  else
    0 < value && 2 * value ^ 2 ≤ p && (p ^ 2 + 4 * value ^ 2).gcd trialMultiple == 1

private def HasWitness (p : ℕ) : Prop :=
  p.Prime → p ≠ 811 →
    ∃ h : ℕ, 0 < h ∧ 2 * h ^ 2 ≤ p ∧ (p ^ 2 + 4 * h ^ 2).Prime

private theorem checkEntry_sound {p entry : ℕ} (hlo : 501 ≤ p) (hhi : p ≤ 10000)
    (checked : checkEntry p entry = true) : HasWitness p := by
  intro hp he
  simp only [checkEntry] at checked
  split at checked
  · exact (he (beq_iff_eq.mp checked)).elim
  · split at checked
    · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at checked
      have hdvd := Nat.dvd_of_mod_eq_zero checked.2
      exact ((Nat.prime_def_lt'.mp hp).2 _ checked.1.1 checked.1.2 hdvd).elim
    · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at checked
      refine ⟨entry / 2, checked.1.1, checked.1.2, primeOfGcd ?_ ?_ checked.2⟩
      · have hp2 : 501 * 501 ≤ p * p := Nat.mul_le_mul hlo hlo
        simpa only [pow_two] using
          (show 2 ≤ p * p + 4 * (entry / 2) ^ 2 by omega)
      · have hp2 : p * p ≤ 10000 * 10000 := Nat.mul_le_mul hhi hhi
        have hh := checked.1.2
        simp only [pow_two] at hh ⊢
        omega

private def checkRun : ℕ → List ℕ → Bool
  | _, [] => true
  | p, entry :: entries => checkEntry p entry && checkRun (p + 1) entries

private theorem checkRun_sound {a : ℕ} {entries : List ℕ} (checked : checkRun a entries = true) :
    ∀ p, a ≤ p → p < a + entries.length → 501 ≤ p → p ≤ 10000 → HasWitness p := by
  induction entries generalizing a with
  | nil =>
    intro p ha hb
    simp only [List.length_nil, Nat.add_zero] at hb
    omega
  | cons entry entries ih =>
    simp only [checkRun, Bool.and_eq_true] at checked
    intro p ha hb hlo hhi
    by_cases heq : p = a
    · subst p
      exact checkEntry_sound hlo hhi checked.1
    · simp only [List.length_cons] at hb
      exact ih checked.2 p (by omega) (by omega) hlo hhi

private theorem witnessInterval {a b : ℕ} {entries : List ℕ} (hlo : 501 ≤ a)
    (hhi : b ≤ 10001) (hlen : a + entries.length = b) (checked : checkRun a entries = true) :
    ∀ p, a ≤ p → p < b → HasWitness p := by
  intro p ha hb
  exact checkRun_sound checked p ha (by omega) (by omega) (by omega)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem witnesses_501 : ∀ p, 501 ≤ p → p < 629 → HasWitness p :=
  witnessInterval (entries := [7, 5, 2, 5, 11, 5, 7, 5, 14, 5, 15, 5, 7, 5, 11, 5, 23, 5, 7, 5, 14, 5,
      10, 5, 7, 5, 35, 5, 47, 5, 7, 5, 27, 5, 11, 5, 7, 5, 15, 5, 6, 5, 7, 5,
      11, 5, 2, 5, 7, 5, 39, 5, 15, 5, 7, 5, 8, 5, 27, 5, 7, 5, 22, 5, 11, 5,
      7, 5, 6, 5, 4, 5, 7, 5, 11, 5, 2, 5, 7, 5, 15, 5, 23, 5, 7, 5, 18, 5,
      39, 5, 7, 5, 2, 5, 11, 5, 7, 5, 10, 5, 4, 5, 7, 5, 11, 5, 2, 5, 7, 5,
      27, 5, 2, 5, 7, 5, 8, 5, 10, 5, 7, 5, 15, 5, 11, 5, 7, 5])
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem witnesses_629 : ∀ p, 629 ≤ p → p < 757 → HasWitness p :=
  witnessInterval (entries := [35, 5, 10, 5, 7, 5, 11, 5, 15, 5, 7, 5, 26, 5, 20, 5, 7, 5, 10, 5, 23, 5,
      7, 5, 12, 5, 11, 5, 7, 5, 4, 5, 6, 5, 7, 5, 11, 5, 47, 5, 7, 5, 23, 5,
      10, 5, 7, 5, 2, 5, 15, 5, 7, 5, 8, 5, 11, 5, 7, 5, 27, 5, 4, 5, 7, 5,
      11, 5, 35, 5, 7, 5, 4, 5, 39, 5, 7, 5, 15, 5, 6, 5, 7, 5, 47, 5, 11, 5,
      7, 5, 4, 5, 15, 5, 7, 5, 11, 5, 10, 5, 7, 5, 35, 5, 22, 5, 7, 5, 23, 5,
      4, 5, 7, 5, 2, 5, 11, 5, 7, 5, 15, 5, 4, 5, 7, 5, 11, 5])
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem witnesses_757 : ∀ p, 757 ≤ p → p < 885 → HasWitness p :=
  witnessInterval (entries := [38, 5, 7, 5, 20, 5, 15, 5, 7, 5, 27, 5, 4, 5, 7, 5, 8, 5, 11, 5, 7, 5,
      39, 5, 23, 5, 7, 5, 11, 5, 2, 5, 7, 5, 15, 5, 27, 5, 7, 5, 10, 5, 35, 5,
      7, 5, 23, 5, 11, 5, 7, 5, 26, 5, 0, 5, 7, 5, 11, 5, 39, 5, 7, 5, 4, 5,
      2, 5, 7, 5, 2, 5, 6, 5, 7, 5, 15, 5, 11, 5, 7, 5, 6, 5, 59, 5, 7, 5,
      11, 5, 15, 5, 7, 5, 47, 5, 2, 5, 7, 5, 10, 5, 4, 5, 7, 5, 8, 5, 11, 5,
      7, 5, 23, 5, 27, 5, 7, 5, 11, 5, 12, 5, 7, 5, 4, 5, 2, 5])
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem witnesses_885 : ∀ p, 885 ≤ p → p < 1013 → HasWitness p :=
  witnessInterval (entries := [7, 5, 8, 5, 15, 5, 7, 5, 39, 5, 11, 5, 7, 5, 59, 5, 35, 5, 7, 5, 11, 5,
      8, 5, 7, 5, 14, 5, 23, 5, 7, 5, 15, 5, 14, 5, 7, 5, 27, 5, 11, 5, 7, 5,
      40, 5, 15, 5, 7, 5, 11, 5, 12, 5, 7, 5, 4, 5, 47, 5, 7, 5, 12, 5, 27, 5,
      7, 5, 2, 5, 11, 5, 7, 5, 15, 5, 63, 5, 7, 5, 11, 5, 2, 5, 7, 5, 4, 5,
      15, 5, 7, 5, 18, 5, 23, 5, 7, 5, 2, 5, 11, 5, 7, 5, 47, 5, 4, 5, 7, 5,
      11, 5, 2, 5, 7, 5, 15, 5, 35, 5, 7, 5, 39, 5, 4, 5, 7, 5])
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem witnesses_1013 : ∀ p, 1013 ≤ p → p < 1141 → HasWitness p :=
  witnessInterval (entries := [12, 5, 11, 5, 7, 5, 16, 5, 26, 5, 7, 5, 11, 5, 27, 5, 7, 5, 4, 5, 20, 5,
      7, 5, 35, 5, 10, 5, 7, 5, 15, 5, 11, 5, 7, 5, 24, 5, 14, 5, 7, 5, 11, 5,
      15, 5, 7, 5, 26, 5, 18, 5, 7, 5, 23, 5, 4, 5, 7, 5, 59, 5, 11, 5, 7, 5,
      27, 5, 47, 5, 7, 5, 11, 5, 2, 5, 7, 5, 10, 5, 30, 5, 7, 5, 10, 5, 15, 5,
      7, 5, 20, 5, 11, 5, 7, 5, 4, 5, 23, 5, 7, 5, 11, 5, 2, 5, 7, 5, 39, 5,
      2, 5, 7, 5, 15, 5, 20, 5, 7, 5, 23, 5, 11, 5, 7, 5, 35, 5])
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem witnesses_1141 : ∀ p, 1141 ≤ p → p < 1269 → HasWitness p :=
  witnessInterval (entries := [15, 5, 7, 5, 11, 5, 63, 5, 7, 5, 6, 5, 10, 5, 7, 5, 27, 5, 39, 5, 7, 5,
      10, 5, 11, 5, 7, 5, 15, 5, 20, 5, 7, 5, 11, 5, 23, 5, 7, 5, 4, 5, 15, 5,
      7, 5, 8, 5, 59, 5, 7, 5, 30, 5, 11, 5, 7, 5, 23, 5, 6, 5, 7, 5, 11, 5,
      35, 5, 7, 5, 15, 5, 8, 5, 7, 5, 8, 5, 47, 5, 7, 5, 10, 5, 11, 5, 7, 5,
      6, 5, 4, 5, 7, 5, 11, 5, 2, 5, 7, 5, 35, 5, 23, 5, 7, 5, 59, 5, 6, 5,
      7, 5, 15, 5, 11, 5, 7, 5, 20, 5, 27, 5, 7, 5, 11, 5, 15, 5])
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem witnesses_1269 : ∀ p, 1269 ≤ p → p < 1397 → HasWitness p :=
  witnessInterval (entries := [7, 5, 63, 5, 39, 5, 7, 5, 10, 5, 30, 5, 7, 5, 8, 5, 11, 5, 7, 5, 6, 5,
      10, 5, 7, 5, 11, 5, 22, 5, 7, 5, 6, 5, 8, 5, 7, 5, 18, 5, 15, 5, 7, 5,
      27, 5, 11, 5, 7, 5, 14, 5, 4, 5, 7, 5, 11, 5, 10, 5, 7, 5, 23, 5, 63, 5,
      7, 5, 15, 5, 27, 5, 7, 5, 35, 5, 11, 5, 7, 5, 39, 5, 15, 5, 7, 5, 11, 5,
      47, 5, 7, 5, 36, 5, 59, 5, 7, 5, 2, 5, 75, 5, 7, 5, 20, 5, 11, 5, 7, 5,
      15, 5, 14, 5, 7, 5, 11, 5, 39, 5, 7, 5, 27, 5, 15, 5, 7, 5])
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem witnesses_1397 : ∀ p, 1397 ≤ p → p < 1525 → HasWitness p :=
  witnessInterval (entries := [23, 5, 10, 5, 7, 5, 47, 5, 11, 5, 7, 5, 6, 5, 35, 5, 7, 5, 11, 5, 27, 5,
      7, 5, 15, 5, 2, 5, 7, 5, 8, 5, 6, 5, 7, 5, 8, 5, 11, 5, 7, 5, 4, 5,
      23, 5, 7, 5, 11, 5, 2, 5, 7, 5, 4, 5, 10, 5, 7, 5, 63, 5, 4, 5, 7, 5,
      15, 5, 11, 5, 7, 5, 27, 5, 14, 5, 7, 5, 11, 5, 15, 5, 7, 5, 14, 5, 12, 5,
      7, 5, 8, 5, 14, 5, 7, 5, 8, 5, 11, 5, 7, 5, 10, 5, 39, 5, 7, 5, 11, 5,
      23, 5, 7, 5, 4, 5, 35, 5, 7, 5, 75, 5, 15, 5, 7, 5, 2, 5])
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem witnesses_1525 : ∀ p, 1525 ≤ p → p < 1653 → HasWitness p :=
  witnessInterval (entries := [11, 5, 7, 5, 23, 5, 6, 5, 7, 5, 11, 5, 59, 5, 7, 5, 47, 5, 2, 5, 7, 5,
      15, 5, 14, 5, 7, 5, 20, 5, 11, 5, 7, 5, 10, 5, 15, 5, 7, 5, 11, 5, 8, 5,
      7, 5, 26, 5, 23, 5, 7, 5, 39, 5, 10, 5, 7, 5, 10, 5, 11, 5, 7, 5, 15, 5,
      75, 5, 7, 5, 11, 5, 32, 5, 7, 5, 4, 5, 15, 5, 7, 5, 18, 5, 4, 5, 7, 5,
      2, 5, 11, 5, 7, 5, 6, 5, 4, 5, 7, 5, 11, 5, 2, 5, 7, 5, 15, 5, 47, 5,
      7, 5, 2, 5, 23, 5, 7, 5, 63, 5, 11, 5, 7, 5, 35, 5, 27, 5])
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem witnesses_1653 : ∀ p, 1653 ≤ p → p < 1781 → HasWitness p :=
  witnessInterval (entries := [7, 5, 11, 5, 28, 5, 7, 5, 23, 5, 20, 5, 7, 5, 10, 5, 4, 5, 7, 5, 15, 5,
      11, 5, 7, 5, 47, 5, 83, 5, 7, 5, 11, 5, 15, 5, 7, 5, 39, 5, 58, 5, 7, 5,
      8, 5, 40, 5, 7, 5, 27, 5, 11, 5, 7, 5, 14, 5, 59, 5, 7, 5, 11, 5, 35, 5,
      7, 5, 6, 5, 2, 5, 7, 5, 23, 5, 15, 5, 7, 5, 8, 5, 11, 5, 7, 5, 75, 5,
      16, 5, 7, 5, 11, 5, 8, 5, 7, 5, 35, 5, 2, 5, 7, 5, 15, 5, 10, 5, 7, 5,
      83, 5, 11, 5, 7, 5, 59, 5, 15, 5, 7, 5, 11, 5, 10, 5, 7, 5])
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem witnesses_1781 : ∀ p, 1781 ≤ p → p < 1909 → HasWitness p :=
  witnessInterval (entries := [27, 5, 18, 5, 7, 5, 10, 5, 6, 5, 7, 5, 23, 5, 11, 5, 7, 5, 15, 5, 6, 5,
      7, 5, 11, 5, 27, 5, 7, 5, 4, 5, 15, 5, 7, 5, 47, 5, 35, 5, 7, 5, 12, 5,
      11, 5, 7, 5, 63, 5, 26, 5, 7, 5, 11, 5, 23, 5, 7, 5, 15, 5, 39, 5, 7, 5,
      22, 5, 87, 5, 7, 5, 35, 5, 11, 5, 7, 5, 23, 5, 6, 5, 7, 5, 11, 5, 8, 5,
      7, 5, 16, 5, 20, 5, 7, 5, 22, 5, 6, 5, 7, 5, 15, 5, 11, 5, 7, 5, 4, 5,
      63, 5, 7, 5, 11, 5, 15, 5, 7, 5, 6, 5, 23, 5, 7, 5, 18, 5])
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem witnesses_1909 : ∀ p, 1909 ≤ p → p < 2037 → HasWitness p :=
  witnessInterval (entries := [47, 5, 7, 5, 22, 5, 11, 5, 7, 5, 39, 5, 35, 5, 7, 5, 11, 5, 83, 5, 7, 5,
      10, 5, 10, 5, 7, 5, 27, 5, 15, 5, 7, 5, 59, 5, 11, 5, 7, 5, 6, 5, 6, 5,
      7, 5, 11, 5, 39, 5, 7, 5, 75, 5, 27, 5, 7, 5, 15, 5, 23, 5, 7, 5, 10, 5,
      11, 5, 7, 5, 14, 5, 15, 5, 7, 5, 11, 5, 2, 5, 7, 5, 23, 5, 8, 5, 7, 5,
      8, 5, 4, 5, 7, 5, 2, 5, 11, 5, 7, 5, 15, 5, 24, 5, 7, 5, 11, 5, 8, 5,
      7, 5, 87, 5, 15, 5, 7, 5, 12, 5, 4, 5, 7, 5, 39, 5, 11, 5])
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem witnesses_2037 : ∀ p, 2037 ≤ p → p < 2165 → HasWitness p :=
  witnessInterval (entries := [7, 5, 14, 5, 27, 5, 7, 5, 11, 5, 47, 5, 7, 5, 15, 5, 10, 5, 7, 5, 23, 5,
      59, 5, 7, 5, 18, 5, 11, 5, 7, 5, 24, 5, 39, 5, 7, 5, 11, 5, 63, 5, 7, 5,
      10, 5, 20, 5, 7, 5, 2, 5, 10, 5, 7, 5, 15, 5, 11, 5, 7, 5, 20, 5, 23, 5,
      7, 5, 11, 5, 15, 5, 7, 5, 6, 5, 18, 5, 7, 5, 59, 5, 27, 5, 7, 5, 23, 5,
      11, 5, 7, 5, 4, 5, 20, 5, 7, 5, 11, 5, 10, 5, 7, 5, 14, 5, 2, 5, 7, 5,
      39, 5, 15, 5, 7, 5, 8, 5, 11, 5, 7, 5, 35, 5, 34, 5, 7, 5])
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem witnesses_2165 : ∀ p, 2165 ≤ p → p < 2293 → HasWitness p :=
  witnessInterval (entries := [11, 5, 23, 5, 7, 5, 27, 5, 83, 5, 7, 5, 15, 5, 6, 5, 7, 5, 75, 5, 11, 5,
      7, 5, 23, 5, 15, 5, 7, 5, 11, 5, 27, 5, 7, 5, 63, 5, 8, 5, 7, 5, 10, 5,
      95, 5, 7, 5, 10, 5, 11, 5, 7, 5, 15, 5, 40, 5, 7, 5, 11, 5, 35, 5, 7, 5,
      47, 5, 15, 5, 7, 5, 20, 5, 4, 5, 7, 5, 12, 5, 11, 5, 7, 5, 27, 5, 14, 5,
      7, 5, 11, 5, 75, 5, 7, 5, 15, 5, 63, 5, 7, 5, 18, 5, 14, 5, 7, 5, 12, 5,
      11, 5, 7, 5, 87, 5, 10, 5, 7, 5, 11, 5, 12, 5, 7, 5, 59, 5])
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem witnesses_2293 : ∀ p, 2293 ≤ p → p < 2421 → HasWitness p :=
  witnessInterval (entries := [10, 5, 7, 5, 30, 5, 23, 5, 7, 5, 15, 5, 11, 5, 7, 5, 10, 5, 20, 5, 7, 5,
      11, 5, 15, 5, 7, 5, 23, 5, 47, 5, 7, 5, 27, 5, 35, 5, 7, 5, 2, 5, 11, 5,
      7, 5, 14, 5, 4, 5, 7, 5, 11, 5, 12, 5, 7, 5, 6, 5, 27, 5, 7, 5, 28, 5,
      15, 5, 7, 5, 35, 5, 11, 5, 7, 5, 47, 5, 44, 5, 7, 5, 11, 5, 2, 5, 7, 5,
      20, 5, 10, 5, 7, 5, 15, 5, 6, 5, 7, 5, 10, 5, 11, 5, 7, 5, 6, 5, 15, 5,
      7, 5, 11, 5, 59, 5, 7, 5, 6, 5, 39, 5, 7, 5, 10, 5, 83, 5])
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem witnesses_2421 : ∀ p, 2421 ≤ p → p < 2549 → HasWitness p :=
  witnessInterval (entries := [7, 5, 8, 5, 11, 5, 7, 5, 15, 5, 23, 5, 7, 5, 11, 5, 8, 5, 7, 5, 20, 5,
      15, 5, 7, 5, 8, 5, 63, 5, 7, 5, 23, 5, 11, 5, 7, 5, 4, 5, 47, 5, 7, 5,
      11, 5, 10, 5, 7, 5, 15, 5, 12, 5, 7, 5, 2, 5, 75, 5, 7, 5, 27, 5, 11, 5,
      7, 5, 39, 5, 95, 5, 7, 5, 11, 5, 23, 5, 7, 5, 83, 5, 10, 5, 7, 5, 47, 5,
      27, 5, 7, 5, 15, 5, 11, 5, 7, 5, 23, 5, 4, 5, 7, 5, 11, 5, 15, 5, 7, 5,
      30, 5, 35, 5, 7, 5, 87, 5, 16, 5, 7, 5, 2, 5, 11, 5, 7, 5])
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem witnesses_2549 : ∀ p, 2549 ≤ p → p < 2677 → HasWitness p :=
  witnessInterval (entries := [26, 5, 10, 5, 7, 5, 11, 5, 8, 5, 7, 5, 27, 5, 23, 5, 7, 5, 35, 5, 15, 5,
      7, 5, 63, 5, 11, 5, 7, 5, 6, 5, 59, 5, 7, 5, 11, 5, 27, 5, 7, 5, 24, 5,
      38, 5, 7, 5, 15, 5, 47, 5, 7, 5, 39, 5, 11, 5, 7, 5, 4, 5, 15, 5, 7, 5,
      11, 5, 10, 5, 7, 5, 6, 5, 87, 5, 7, 5, 75, 5, 23, 5, 7, 5, 2, 5, 11, 5,
      7, 5, 15, 5, 39, 5, 7, 5, 11, 5, 10, 5, 7, 5, 23, 5, 15, 5, 7, 5, 30, 5,
      10, 5, 7, 5, 8, 5, 11, 5, 7, 5, 35, 5, 10, 5, 7, 5, 11, 5])
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem witnesses_2677 : ∀ p, 2677 ≤ p → p < 2805 → HasWitness p :=
  witnessInterval (entries := [20, 5, 7, 5, 15, 5, 8, 5, 7, 5, 2, 5, 26, 5, 7, 5, 2, 5, 11, 5, 7, 5,
      4, 5, 75, 5, 7, 5, 11, 5, 10, 5, 7, 5, 10, 5, 10, 5, 7, 5, 23, 5, 24, 5,
      7, 5, 15, 5, 11, 5, 7, 5, 10, 5, 26, 5, 7, 5, 11, 5, 15, 5, 7, 5, 14, 5,
      27, 5, 7, 5, 83, 5, 34, 5, 7, 5, 8, 5, 11, 5, 7, 5, 63, 5, 23, 5, 7, 5,
      11, 5, 20, 5, 7, 5, 35, 5, 95, 5, 7, 5, 2, 5, 15, 5, 7, 5, 23, 5, 11, 5,
      7, 5, 6, 5, 30, 5, 7, 5, 11, 5, 20, 5, 7, 5, 10, 5, 10, 5])
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem witnesses_2805 : ∀ p, 2805 ≤ p → p < 2933 → HasWitness p :=
  witnessInterval (entries := [7, 5, 15, 5, 107, 5, 7, 5, 59, 5, 11, 5, 7, 5, 4, 5, 15, 5, 7, 5, 11, 5,
      23, 5, 7, 5, 39, 5, 2, 5, 7, 5, 12, 5, 35, 5, 7, 5, 2, 5, 11, 5, 7, 5,
      15, 5, 4, 5, 7, 5, 11, 5, 8, 5, 7, 5, 10, 5, 15, 5, 7, 5, 95, 5, 39, 5,
      7, 5, 27, 5, 11, 5, 7, 5, 16, 5, 87, 5, 7, 5, 11, 5, 2, 5, 7, 5, 15, 5,
      23, 5, 7, 5, 12, 5, 27, 5, 7, 5, 2, 5, 11, 5, 7, 5, 14, 5, 83, 5, 7, 5,
      11, 5, 2, 5, 7, 5, 47, 5, 75, 5, 7, 5, 18, 5, 59, 5, 7, 5])
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem witnesses_2933 : ∀ p, 2933 ≤ p → p < 3061 → HasWitness p :=
  witnessInterval (entries := [15, 5, 11, 5, 7, 5, 10, 5, 35, 5, 7, 5, 11, 5, 15, 5, 7, 5, 27, 5, 18, 5,
      7, 5, 2, 5, 23, 5, 7, 5, 10, 5, 11, 5, 7, 5, 26, 5, 6, 5, 7, 5, 11, 5,
      27, 5, 7, 5, 23, 5, 39, 5, 7, 5, 59, 5, 15, 5, 7, 5, 83, 5, 11, 5, 7, 5,
      4, 5, 14, 5, 7, 5, 11, 5, 63, 5, 7, 5, 30, 5, 47, 5, 7, 5, 15, 5, 4, 5,
      7, 5, 2, 5, 11, 5, 7, 5, 27, 5, 15, 5, 7, 5, 11, 5, 2, 5, 7, 5, 14, 5,
      35, 5, 7, 5, 23, 5, 6, 5, 7, 5, 87, 5, 11, 5, 7, 5, 15, 5])
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem witnesses_3061 : ∀ p, 3061 ≤ p → p < 3189 → HasWitness p :=
  witnessInterval (entries := [6, 5, 7, 5, 11, 5, 20, 5, 7, 5, 75, 5, 15, 5, 7, 5, 35, 5, 4, 5, 7, 5,
      12, 5, 11, 5, 7, 5, 4, 5, 23, 5, 7, 5, 11, 5, 39, 5, 7, 5, 15, 5, 59, 5,
      7, 5, 27, 5, 24, 5, 7, 5, 23, 5, 11, 5, 7, 5, 4, 5, 10, 5, 7, 5, 11, 5,
      107, 5, 7, 5, 63, 5, 27, 5, 7, 5, 8, 5, 87, 5, 7, 5, 15, 5, 11, 5, 7, 5,
      95, 5, 47, 5, 7, 5, 11, 5, 15, 5, 7, 5, 59, 5, 2, 5, 7, 5, 10, 5, 14, 5,
      7, 5, 39, 5, 11, 5, 7, 5, 23, 5, 24, 5, 7, 5, 11, 5, 8, 5])
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem witnesses_3189 : ∀ p, 3189 ≤ p → p < 3317 → HasWitness p :=
  witnessInterval (entries := [7, 5, 10, 5, 63, 5, 7, 5, 47, 5, 15, 5, 7, 5, 8, 5, 11, 5, 7, 5, 30, 5,
      27, 5, 7, 5, 11, 5, 8, 5, 7, 5, 6, 5, 23, 5, 7, 5, 15, 5, 10, 5, 7, 5,
      107, 5, 11, 5, 7, 5, 83, 5, 15, 5, 7, 5, 11, 5, 35, 5, 7, 5, 20, 5, 22, 5,
      7, 5, 12, 5, 4, 5, 7, 5, 27, 5, 11, 5, 7, 5, 15, 5, 20, 5, 7, 5, 11, 5,
      59, 5, 7, 5, 35, 5, 15, 5, 7, 5, 39, 5, 23, 5, 7, 5, 75, 5, 11, 5, 7, 5,
      10, 5, 4, 5, 7, 5, 11, 5, 20, 5, 7, 5, 15, 5, 12, 5, 7, 5])
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem witnesses_3317 : ∀ p, 3317 ≤ p → p < 3445 → HasWitness p :=
  witnessInterval (entries := [63, 5, 4, 5, 7, 5, 8, 5, 11, 5, 7, 5, 4, 5, 16, 5, 7, 5, 11, 5, 95, 5,
      7, 5, 27, 5, 2, 5, 7, 5, 10, 5, 35, 5, 7, 5, 15, 5, 11, 5, 7, 5, 20, 5,
      10, 5, 7, 5, 11, 5, 15, 5, 7, 5, 16, 5, 10, 5, 7, 5, 23, 5, 63, 5, 7, 5,
      35, 5, 11, 5, 7, 5, 14, 5, 44, 5, 7, 5, 11, 5, 87, 5, 7, 5, 39, 5, 83, 5,
      7, 5, 2, 5, 15, 5, 7, 5, 12, 5, 11, 5, 7, 5, 27, 5, 23, 5, 7, 5, 11, 5,
      47, 5, 7, 5, 95, 5, 2, 5, 7, 5, 15, 5, 39, 5, 7, 5, 23, 5])
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem witnesses_3445 : ∀ p, 3445 ≤ p → p < 3573 → HasWitness p :=
  witnessInterval (entries := [11, 5, 7, 5, 50, 5, 15, 5, 7, 5, 11, 5, 2, 5, 7, 5, 10, 5, 2, 5, 7, 5,
      22, 5, 6, 5, 7, 5, 47, 5, 11, 5, 7, 5, 15, 5, 119, 5, 7, 5, 11, 5, 23, 5,
      7, 5, 6, 5, 15, 5, 7, 5, 27, 5, 14, 5, 7, 5, 63, 5, 11, 5, 7, 5, 23, 5,
      6, 5, 7, 5, 11, 5, 18, 5, 7, 5, 15, 5, 27, 5, 7, 5, 10, 5, 26, 5, 7, 5,
      30, 5, 11, 5, 7, 5, 10, 5, 24, 5, 7, 5, 11, 5, 22, 5, 7, 5, 107, 5, 23, 5,
      7, 5, 2, 5, 6, 5, 7, 5, 15, 5, 11, 5, 7, 5, 87, 5, 50, 5])
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem witnesses_3573 : ∀ p, 3573 ≤ p → p < 3701 → HasWitness p :=
  witnessInterval (entries := [7, 5, 11, 5, 15, 5, 7, 5, 14, 5, 2, 5, 7, 5, 35, 5, 75, 5, 7, 5, 2, 5,
      11, 5, 7, 5, 119, 5, 27, 5, 7, 5, 11, 5, 20, 5, 7, 5, 47, 5, 20, 5, 7, 5,
      8, 5, 15, 5, 7, 5, 48, 5, 11, 5, 7, 5, 39, 5, 4, 5, 7, 5, 11, 5, 20, 5,
      7, 5, 23, 5, 10, 5, 7, 5, 15, 5, 83, 5, 7, 5, 27, 5, 11, 5, 7, 5, 10, 5,
      15, 5, 7, 5, 11, 5, 39, 5, 7, 5, 6, 5, 8, 5, 7, 5, 2, 5, 27, 5, 7, 5,
      59, 5, 11, 5, 7, 5, 15, 5, 10, 5, 7, 5, 11, 5, 58, 5, 7, 5])
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem witnesses_3701 : ∀ p, 3701 ≤ p → p < 3829 → HasWitness p :=
  witnessInterval (entries := [36, 5, 15, 5, 7, 5, 23, 5, 4, 5, 7, 5, 95, 5, 11, 5, 7, 5, 6, 5, 123, 5,
      7, 5, 11, 5, 10, 5, 7, 5, 15, 5, 2, 5, 7, 5, 75, 5, 16, 5, 7, 5, 39, 5,
      11, 5, 7, 5, 47, 5, 23, 5, 7, 5, 11, 5, 27, 5, 7, 5, 26, 5, 107, 5, 7, 5,
      8, 5, 4, 5, 7, 5, 15, 5, 11, 5, 7, 5, 24, 5, 39, 5, 7, 5, 11, 5, 15, 5,
      7, 5, 35, 5, 18, 5, 7, 5, 2, 5, 59, 5, 7, 5, 2, 5, 11, 5, 7, 5, 27, 5,
      75, 5, 7, 5, 11, 5, 23, 5, 7, 5, 6, 5, 10, 5, 7, 5, 87, 5])
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem witnesses_3829 : ∀ p, 3829 ≤ p → p < 3957 → HasWitness p :=
  witnessInterval (entries := [15, 5, 7, 5, 40, 5, 11, 5, 7, 5, 23, 5, 47, 5, 7, 5, 11, 5, 12, 5, 7, 5,
      16, 5, 2, 5, 7, 5, 15, 5, 35, 5, 7, 5, 2, 5, 11, 5, 7, 5, 107, 5, 15, 5,
      7, 5, 11, 5, 22, 5, 7, 5, 6, 5, 23, 5, 7, 5, 27, 5, 20, 5, 7, 5, 35, 5,
      11, 5, 7, 5, 15, 5, 95, 5, 7, 5, 11, 5, 8, 5, 7, 5, 6, 5, 15, 5, 7, 5,
      2, 5, 14, 5, 7, 5, 8, 5, 11, 5, 7, 5, 20, 5, 6, 5, 7, 5, 11, 5, 63, 5,
      7, 5, 15, 5, 18, 5, 7, 5, 10, 5, 23, 5, 7, 5, 119, 5, 11, 5])
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem witnesses_3957 : ∀ p, 3957 ≤ p → p < 4085 → HasWitness p :=
  witnessInterval (entries := [7, 5, 75, 5, 35, 5, 7, 5, 11, 5, 12, 5, 7, 5, 23, 5, 59, 5, 7, 5, 83, 5,
      47, 5, 7, 5, 15, 5, 11, 5, 7, 5, 30, 5, 27, 5, 7, 5, 11, 5, 15, 5, 7, 5,
      6, 5, 22, 5, 7, 5, 10, 5, 39, 5, 7, 5, 10, 5, 11, 5, 7, 5, 20, 5, 24, 5,
      7, 5, 11, 5, 12, 5, 7, 5, 59, 5, 75, 5, 7, 5, 23, 5, 15, 5, 7, 5, 27, 5,
      11, 5, 7, 5, 10, 5, 16, 5, 7, 5, 11, 5, 20, 5, 7, 5, 63, 5, 35, 5, 7, 5,
      15, 5, 27, 5, 7, 5, 8, 5, 11, 5, 7, 5, 6, 5, 15, 5, 7, 5])
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem witnesses_4085 : ∀ p, 4085 ≤ p → p < 4213 → HasWitness p :=
  witnessInterval (entries := [11, 5, 123, 5, 7, 5, 4, 5, 2, 5, 7, 5, 35, 5, 24, 5, 7, 5, 23, 5, 11, 5,
      7, 5, 15, 5, 4, 5, 7, 5, 11, 5, 47, 5, 7, 5, 27, 5, 15, 5, 7, 5, 10, 5,
      10, 5, 7, 5, 2, 5, 11, 5, 7, 5, 4, 5, 83, 5, 7, 5, 11, 5, 23, 5, 7, 5,
      15, 5, 2, 5, 7, 5, 8, 5, 4, 5, 7, 5, 47, 5, 11, 5, 7, 5, 23, 5, 87, 5,
      7, 5, 11, 5, 22, 5, 7, 5, 75, 5, 95, 5, 7, 5, 107, 5, 119, 5, 7, 5, 15, 5,
      11, 5, 7, 5, 27, 5, 14, 5, 7, 5, 11, 5, 15, 5, 7, 5, 6, 5])
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem witnesses_4213 : ∀ p, 4213 ≤ p → p < 4341 → HasWitness p :=
  witnessInterval (entries := [23, 5, 7, 5, 18, 5, 10, 5, 7, 5, 83, 5, 11, 5, 7, 5, 4, 5, 20, 5, 7, 5,
      11, 5, 39, 5, 7, 5, 6, 5, 18, 5, 7, 5, 63, 5, 15, 5, 7, 5, 20, 5, 11, 5,
      7, 5, 6, 5, 4, 5, 7, 5, 11, 5, 35, 5, 7, 5, 10, 5, 22, 5, 7, 5, 15, 5,
      23, 5, 7, 5, 2, 5, 11, 5, 7, 5, 4, 5, 15, 5, 7, 5, 11, 5, 32, 5, 7, 5,
      23, 5, 27, 5, 7, 5, 119, 5, 63, 5, 7, 5, 39, 5, 11, 5, 7, 5, 15, 5, 59, 5,
      7, 5, 11, 5, 18, 5, 7, 5, 123, 5, 15, 5, 7, 5, 10, 5, 4, 5])
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem witnesses_4341 : ∀ p, 4341 ≤ p → p < 4469 → HasWitness p :=
  witnessInterval (entries := [7, 5, 87, 5, 11, 5, 7, 5, 20, 5, 39, 5, 7, 5, 11, 5, 8, 5, 7, 5, 15, 5,
      8, 5, 7, 5, 23, 5, 35, 5, 7, 5, 2, 5, 11, 5, 7, 5, 59, 5, 27, 5, 7, 5,
      11, 5, 83, 5, 7, 5, 6, 5, 47, 5, 7, 5, 12, 5, 107, 5, 7, 5, 15, 5, 11, 5,
      7, 5, 6, 5, 23, 5, 7, 5, 11, 5, 15, 5, 7, 5, 6, 5, 20, 5, 7, 5, 39, 5,
      87, 5, 7, 5, 23, 5, 11, 5, 7, 5, 47, 5, 20, 5, 7, 5, 11, 5, 10, 5, 7, 5,
      4, 5, 123, 5, 7, 5, 18, 5, 15, 5, 7, 5, 30, 5, 11, 5, 7, 5])
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem witnesses_4469 : ∀ p, 4469 ≤ p → p < 4597 → HasWitness p :=
  witnessInterval (entries := [83, 5, 35, 5, 7, 5, 11, 5, 23, 5, 7, 5, 4, 5, 2, 5, 7, 5, 15, 5, 135, 5,
      7, 5, 8, 5, 11, 5, 7, 5, 23, 5, 15, 5, 7, 5, 11, 5, 50, 5, 7, 5, 27, 5,
      12, 5, 7, 5, 2, 5, 24, 5, 7, 5, 2, 5, 11, 5, 7, 5, 15, 5, 47, 5, 7, 5,
      11, 5, 27, 5, 7, 5, 39, 5, 15, 5, 7, 5, 8, 5, 14, 5, 7, 5, 59, 5, 11, 5,
      7, 5, 95, 5, 6, 5, 7, 5, 11, 5, 8, 5, 7, 5, 15, 5, 35, 5, 7, 5, 47, 5,
      39, 5, 7, 5, 2, 5, 11, 5, 7, 5, 27, 5, 6, 5, 7, 5, 11, 5])
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem witnesses_4597 : ∀ p, 4597 ≤ p → p < 4725 → HasWitness p :=
  witnessInterval (entries := [10, 5, 7, 5, 87, 5, 12, 5, 7, 5, 35, 5, 23, 5, 7, 5, 15, 5, 11, 5, 7, 5,
      63, 5, 16, 5, 7, 5, 11, 5, 15, 5, 7, 5, 23, 5, 83, 5, 7, 5, 10, 5, 20, 5,
      7, 5, 2, 5, 11, 5, 7, 5, 6, 5, 4, 5, 7, 5, 11, 5, 10, 5, 7, 5, 119, 5,
      18, 5, 7, 5, 27, 5, 15, 5, 7, 5, 12, 5, 11, 5, 7, 5, 6, 5, 63, 5, 7, 5,
      11, 5, 87, 5, 7, 5, 24, 5, 27, 5, 7, 5, 15, 5, 75, 5, 7, 5, 8, 5, 11, 5,
      7, 5, 35, 5, 15, 5, 7, 5, 11, 5, 107, 5, 7, 5, 4, 5, 28, 5])
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem witnesses_4725 : ∀ p, 4725 ≤ p → p < 4853 → HasWitness p :=
  witnessInterval (entries := [7, 5, 59, 5, 10, 5, 7, 5, 12, 5, 11, 5, 7, 5, 15, 5, 23, 5, 7, 5, 11, 5,
      95, 5, 7, 5, 6, 5, 15, 5, 7, 5, 135, 5, 16, 5, 7, 5, 23, 5, 11, 5, 7, 5,
      39, 5, 27, 5, 7, 5, 11, 5, 35, 5, 7, 5, 15, 5, 2, 5, 7, 5, 18, 5, 6, 5,
      7, 5, 2, 5, 11, 5, 7, 5, 30, 5, 4, 5, 7, 5, 11, 5, 23, 5, 7, 5, 35, 5,
      10, 5, 7, 5, 2, 5, 123, 5, 7, 5, 15, 5, 11, 5, 7, 5, 23, 5, 6, 5, 7, 5,
      11, 5, 15, 5, 7, 5, 95, 5, 59, 5, 7, 5, 75, 5, 27, 5, 7, 5])
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem witnesses_4853 : ∀ p, 4853 ≤ p → p < 4981 → HasWitness p :=
  witnessInterval (entries := [47, 5, 11, 5, 7, 5, 87, 5, 6, 5, 7, 5, 11, 5, 63, 5, 7, 5, 14, 5, 23, 5,
      7, 5, 22, 5, 15, 5, 7, 5, 39, 5, 11, 5, 7, 5, 16, 5, 135, 5, 7, 5, 11, 5,
      119, 5, 7, 5, 27, 5, 8, 5, 7, 5, 15, 5, 6, 5, 7, 5, 35, 5, 11, 5, 7, 5,
      6, 5, 15, 5, 7, 5, 11, 5, 27, 5, 7, 5, 10, 5, 8, 5, 7, 5, 8, 5, 23, 5,
      7, 5, 8, 5, 11, 5, 7, 5, 15, 5, 26, 5, 7, 5, 11, 5, 2, 5, 7, 5, 23, 5,
      15, 5, 7, 5, 2, 5, 26, 5, 7, 5, 8, 5, 11, 5, 7, 5, 27, 5])
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem witnesses_4981 : ∀ p, 4981 ≤ p → p < 5109 → HasWitness p :=
  witnessInterval (entries := [35, 5, 7, 5, 11, 5, 8, 5, 7, 5, 15, 5, 22, 5, 7, 5, 39, 5, 6, 5, 7, 5,
      2, 5, 11, 5, 7, 5, 4, 5, 24, 5, 7, 5, 11, 5, 59, 5, 7, 5, 14, 5, 52, 5,
      7, 5, 23, 5, 95, 5, 7, 5, 15, 5, 11, 5, 7, 5, 10, 5, 143, 5, 7, 5, 11, 5,
      15, 5, 7, 5, 6, 5, 63, 5, 7, 5, 27, 5, 4, 5, 7, 5, 123, 5, 11, 5, 7, 5,
      75, 5, 23, 5, 7, 5, 11, 5, 18, 5, 7, 5, 24, 5, 27, 5, 7, 5, 2, 5, 15, 5,
      7, 5, 23, 5, 11, 5, 7, 5, 20, 5, 10, 5, 7, 5, 11, 5, 18, 5])
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem witnesses_5109 : ∀ p, 5109 ≤ p → p < 5237 → HasWitness p :=
  witnessInterval (entries := [7, 5, 39, 5, 2, 5, 7, 5, 15, 5, 14, 5, 7, 5, 95, 5, 11, 5, 7, 5, 47, 5,
      15, 5, 7, 5, 11, 5, 23, 5, 7, 5, 107, 5, 75, 5, 7, 5, 2, 5, 39, 5, 7, 5,
      2, 5, 11, 5, 7, 5, 15, 5, 27, 5, 7, 5, 11, 5, 12, 5, 7, 5, 10, 5, 15, 5,
      7, 5, 63, 5, 16, 5, 7, 5, 143, 5, 11, 5, 7, 5, 4, 5, 59, 5, 7, 5, 11, 5,
      12, 5, 7, 5, 15, 5, 23, 5, 7, 5, 83, 5, 10, 5, 7, 5, 27, 5, 11, 5, 7, 5,
      35, 5, 47, 5, 7, 5, 11, 5, 10, 5, 7, 5, 4, 5, 8, 5, 7, 5])
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem witnesses_5237 : ∀ p, 5237 ≤ p → p < 5365 → HasWitness p :=
  witnessInterval (entries := [48, 5, 27, 5, 7, 5, 15, 5, 11, 5, 7, 5, 59, 5, 119, 5, 7, 5, 11, 5, 15, 5,
      7, 5, 26, 5, 39, 5, 7, 5, 47, 5, 23, 5, 7, 5, 10, 5, 11, 5, 7, 5, 4, 5,
      6, 5, 7, 5, 11, 5, 35, 5, 7, 5, 23, 5, 135, 5, 7, 5, 2, 5, 15, 5, 7, 5,
      20, 5, 11, 5, 7, 5, 46, 5, 95, 5, 7, 5, 11, 5, 27, 5, 7, 5, 35, 5, 2, 5,
      7, 5, 15, 5, 147, 5, 7, 5, 12, 5, 11, 5, 7, 5, 39, 5, 15, 5, 7, 5, 11, 5,
      10, 5, 7, 5, 26, 5, 107, 5, 7, 5, 23, 5, 47, 5, 7, 5, 63, 5])
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem witnesses_5365 : ∀ p, 5365 ≤ p → p < 5493 → HasWitness p :=
  witnessInterval (entries := [11, 5, 7, 5, 15, 5, 83, 5, 7, 5, 11, 5, 39, 5, 7, 5, 10, 5, 15, 5, 7, 5,
      22, 5, 35, 5, 7, 5, 8, 5, 11, 5, 7, 5, 14, 5, 23, 5, 7, 5, 11, 5, 10, 5,
      7, 5, 15, 5, 18, 5, 7, 5, 28, 5, 4, 5, 7, 5, 23, 5, 11, 5, 7, 5, 123, 5,
      6, 5, 7, 5, 11, 5, 10, 5, 7, 5, 6, 5, 10, 5, 7, 5, 27, 5, 4, 5, 7, 5,
      15, 5, 11, 5, 7, 5, 107, 5, 87, 5, 7, 5, 11, 5, 15, 5, 7, 5, 14, 5, 27, 5,
      7, 5, 2, 5, 10, 5, 7, 5, 8, 5, 11, 5, 7, 5, 23, 5, 35, 5])
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem witnesses_5493 : ∀ p, 5493 ≤ p → p < 5621 → HasWitness p :=
  witnessInterval (entries := [7, 5, 11, 5, 47, 5, 7, 5, 4, 5, 2, 5, 7, 5, 8, 5, 15, 5, 7, 5, 75, 5,
      11, 5, 7, 5, 6, 5, 4, 5, 7, 5, 11, 5, 12, 5, 7, 5, 6, 5, 23, 5, 7, 5,
      15, 5, 59, 5, 7, 5, 47, 5, 11, 5, 7, 5, 63, 5, 15, 5, 7, 5, 11, 5, 2, 5,
      7, 5, 135, 5, 12, 5, 7, 5, 39, 5, 10, 5, 7, 5, 48, 5, 11, 5, 7, 5, 15, 5,
      16, 5, 7, 5, 11, 5, 75, 5, 7, 5, 4, 5, 15, 5, 7, 5, 59, 5, 23, 5, 7, 5,
      27, 5, 11, 5, 7, 5, 143, 5, 63, 5, 7, 5, 11, 5, 83, 5, 7, 5])
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem witnesses_5621 : ∀ p, 5621 ≤ p → p < 5749 → HasWitness p :=
  witnessInterval (entries := [15, 5, 2, 5, 7, 5, 35, 5, 27, 5, 7, 5, 87, 5, 11, 5, 7, 5, 36, 5, 4, 5,
      7, 5, 11, 5, 32, 5, 7, 5, 24, 5, 8, 5, 7, 5, 2, 5, 14, 5, 7, 5, 15, 5,
      11, 5, 7, 5, 4, 5, 107, 5, 7, 5, 11, 5, 15, 5, 7, 5, 27, 5, 2, 5, 7, 5,
      23, 5, 6, 5, 7, 5, 20, 5, 11, 5, 7, 5, 83, 5, 6, 5, 7, 5, 11, 5, 27, 5,
      7, 5, 10, 5, 59, 5, 7, 5, 8, 5, 15, 5, 7, 5, 119, 5, 11, 5, 7, 5, 35, 5,
      23, 5, 7, 5, 11, 5, 10, 5, 7, 5, 4, 5, 10, 5, 7, 5, 15, 5])
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem witnesses_5749 : ∀ p, 5749 ≤ p → p < 5877 → HasWitness p :=
  witnessInterval (entries := [4, 5, 7, 5, 23, 5, 11, 5, 7, 5, 27, 5, 15, 5, 7, 5, 11, 5, 147, 5, 7, 5,
      59, 5, 47, 5, 7, 5, 107, 5, 6, 5, 7, 5, 50, 5, 11, 5, 7, 5, 15, 5, 6, 5,
      7, 5, 11, 5, 23, 5, 7, 5, 6, 5, 15, 5, 7, 5, 2, 5, 75, 5, 7, 5, 8, 5,
      11, 5, 7, 5, 23, 5, 4, 5, 7, 5, 11, 5, 10, 5, 7, 5, 15, 5, 39, 5, 7, 5,
      27, 5, 24, 5, 7, 5, 42, 5, 11, 5, 7, 5, 6, 5, 14, 5, 7, 5, 11, 5, 18, 5,
      7, 5, 4, 5, 23, 5, 7, 5, 2, 5, 6, 5, 7, 5, 15, 5, 11, 5])
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem witnesses_5877 : ∀ p, 5877 ≤ p → p < 6005 → HasWitness p :=
  witnessInterval (entries := [7, 5, 4, 5, 6, 5, 7, 5, 11, 5, 15, 5, 7, 5, 87, 5, 143, 5, 7, 5, 20, 5,
      35, 5, 7, 5, 2, 5, 11, 5, 7, 5, 39, 5, 47, 5, 7, 5, 11, 5, 123, 5, 7, 5,
      63, 5, 2, 5, 7, 5, 20, 5, 15, 5, 7, 5, 35, 5, 11, 5, 7, 5, 4, 5, 27, 5,
      7, 5, 11, 5, 39, 5, 7, 5, 23, 5, 2, 5, 7, 5, 15, 5, 119, 5, 7, 5, 135, 5,
      11, 5, 7, 5, 95, 5, 15, 5, 7, 5, 11, 5, 87, 5, 7, 5, 6, 5, 63, 5, 7, 5,
      20, 5, 107, 5, 7, 5, 27, 5, 11, 5, 7, 5, 15, 5, 35, 5, 7, 5])
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem witnesses_6005 : ∀ p, 6005 ≤ p → p < 6133 → HasWitness p :=
  witnessInterval (entries := [11, 5, 20, 5, 7, 5, 10, 5, 15, 5, 7, 5, 23, 5, 27, 5, 7, 5, 39, 5, 11, 5,
      7, 5, 6, 5, 75, 5, 7, 5, 11, 5, 18, 5, 7, 5, 15, 5, 8, 5, 7, 5, 2, 5,
      47, 5, 7, 5, 2, 5, 11, 5, 7, 5, 147, 5, 23, 5, 7, 5, 11, 5, 10, 5, 7, 5,
      27, 5, 12, 5, 7, 5, 119, 5, 20, 5, 7, 5, 15, 5, 11, 5, 7, 5, 4, 5, 6, 5,
      7, 5, 11, 5, 15, 5, 7, 5, 4, 5, 35, 5, 7, 5, 63, 5, 83, 5, 7, 5, 20, 5,
      11, 5, 7, 5, 59, 5, 6, 5, 7, 5, 11, 5, 23, 5, 7, 5, 6, 5])
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem witnesses_6133 : ∀ p, 6133 ≤ p → p < 6261 → HasWitness p :=
  witnessInterval (entries := [8, 5, 7, 5, 35, 5, 15, 5, 7, 5, 12, 5, 11, 5, 7, 5, 23, 5, 4, 5, 7, 5,
      11, 5, 95, 5, 7, 5, 123, 5, 38, 5, 7, 5, 15, 5, 63, 5, 7, 5, 28, 5, 11, 5,
      7, 5, 75, 5, 15, 5, 7, 5, 11, 5, 47, 5, 7, 5, 83, 5, 23, 5, 7, 5, 42, 5,
      30, 5, 7, 5, 2, 5, 11, 5, 7, 5, 15, 5, 4, 5, 7, 5, 11, 5, 8, 5, 7, 5,
      14, 5, 15, 5, 7, 5, 27, 5, 20, 5, 7, 5, 47, 5, 11, 5, 7, 5, 35, 5, 159, 5,
      7, 5, 11, 5, 50, 5, 7, 5, 15, 5, 27, 5, 7, 5, 18, 5, 23, 5])
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem witnesses_6261 : ∀ p, 6261 ≤ p → p < 6389 → HasWitness p :=
  witnessInterval (entries := [7, 5, 30, 5, 11, 5, 7, 5, 10, 5, 16, 5, 7, 5, 11, 5, 2, 5, 7, 5, 23, 5,
      123, 5, 7, 5, 2, 5, 39, 5, 7, 5, 15, 5, 11, 5, 7, 5, 10, 5, 34, 5, 7, 5,
      11, 5, 15, 5, 7, 5, 10, 5, 119, 5, 7, 5, 10, 5, 143, 5, 7, 5, 22, 5, 11, 5,
      7, 5, 30, 5, 27, 5, 7, 5, 11, 5, 12, 5, 7, 5, 35, 5, 28, 5, 7, 5, 23, 5,
      15, 5, 7, 5, 12, 5, 11, 5, 7, 5, 56, 5, 14, 5, 7, 5, 11, 5, 10, 5, 7, 5,
      47, 5, 12, 5, 7, 5, 15, 5, 4, 5, 7, 5, 27, 5, 11, 5, 7, 5])
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem witnesses_6389 : ∀ p, 6389 ≤ p → p < 6517 → HasWitness p :=
  witnessInterval (entries := [6, 5, 15, 5, 7, 5, 11, 5, 12, 5, 7, 5, 75, 5, 39, 5, 7, 5, 87, 5, 27, 5,
      7, 5, 23, 5, 11, 5, 7, 5, 15, 5, 6, 5, 7, 5, 11, 5, 10, 5, 7, 5, 119, 5,
      15, 5, 7, 5, 83, 5, 95, 5, 7, 5, 35, 5, 11, 5, 7, 5, 14, 5, 14, 5, 7, 5,
      11, 5, 23, 5, 7, 5, 15, 5, 47, 5, 7, 5, 59, 5, 4, 5, 7, 5, 30, 5, 11, 5,
      7, 5, 23, 5, 20, 5, 7, 5, 11, 5, 27, 5, 7, 5, 4, 5, 87, 5, 7, 5, 147, 5,
      135, 5, 7, 5, 15, 5, 11, 5, 7, 5, 47, 5, 35, 5, 7, 5, 11, 5])
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem witnesses_6517 : ∀ p, 6517 ≤ p → p < 6645 → HasWitness p :=
  witnessInterval (entries := [15, 5, 7, 5, 4, 5, 23, 5, 7, 5, 123, 5, 16, 5, 7, 5, 95, 5, 11, 5, 7, 5,
      27, 5, 63, 5, 7, 5, 11, 5, 2, 5, 7, 5, 4, 5, 20, 5, 7, 5, 159, 5, 15, 5,
      7, 5, 40, 5, 11, 5, 7, 5, 4, 5, 6, 5, 7, 5, 11, 5, 2, 5, 7, 5, 4, 5,
      59, 5, 7, 5, 15, 5, 23, 5, 7, 5, 39, 5, 11, 5, 7, 5, 6, 5, 15, 5, 7, 5,
      11, 5, 12, 5, 7, 5, 23, 5, 35, 5, 7, 5, 27, 5, 4, 5, 7, 5, 75, 5, 11, 5,
      7, 5, 15, 5, 39, 5, 7, 5, 11, 5, 8, 5, 7, 5, 59, 5, 15, 5])
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem witnesses_6645 : ∀ p, 6645 ≤ p → p < 6773 → HasWitness p :=
  witnessInterval (entries := [7, 5, 35, 5, 123, 5, 7, 5, 18, 5, 11, 5, 7, 5, 4, 5, 4, 5, 7, 5, 11, 5,
      119, 5, 7, 5, 15, 5, 12, 5, 7, 5, 23, 5, 16, 5, 7, 5, 83, 5, 11, 5, 7, 5,
      10, 5, 4, 5, 7, 5, 11, 5, 75, 5, 7, 5, 14, 5, 2, 5, 7, 5, 39, 5, 6, 5,
      7, 5, 15, 5, 11, 5, 7, 5, 6, 5, 23, 5, 7, 5, 11, 5, 15, 5, 7, 5, 107, 5,
      12, 5, 7, 5, 10, 5, 47, 5, 7, 5, 23, 5, 11, 5, 7, 5, 35, 5, 87, 5, 7, 5,
      11, 5, 59, 5, 7, 5, 6, 5, 8, 5, 7, 5, 135, 5, 15, 5, 7, 5])
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem witnesses_6773 : ∀ p, 6773 ≤ p → p < 6901 → HasWitness p :=
  witnessInterval (entries := [27, 5, 11, 5, 7, 5, 36, 5, 10, 5, 7, 5, 11, 5, 23, 5, 7, 5, 6, 5, 8, 5,
      7, 5, 15, 5, 27, 5, 7, 5, 2, 5, 11, 5, 7, 5, 23, 5, 15, 5, 7, 5, 11, 5,
      35, 5, 7, 5, 39, 5, 2, 5, 7, 5, 2, 5, 16, 5, 7, 5, 10, 5, 11, 5, 7, 5,
      15, 5, 4, 5, 7, 5, 11, 5, 83, 5, 7, 5, 27, 5, 15, 5, 7, 5, 12, 5, 39, 5,
      7, 5, 10, 5, 11, 5, 7, 5, 16, 5, 6, 5, 7, 5, 11, 5, 27, 5, 7, 5, 15, 5,
      10, 5, 7, 5, 143, 5, 167, 5, 7, 5, 123, 5, 11, 5, 7, 5, 10, 5])
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem witnesses_6901 : ∀ p, 6901 ≤ p → p < 7029 → HasWitness p :=
  witnessInterval (entries := [135, 5, 7, 5, 11, 5, 10, 5, 7, 5, 10, 5, 63, 5, 7, 5, 10, 5, 23, 5, 7, 5,
      15, 5, 11, 5, 7, 5, 27, 5, 59, 5, 7, 5, 11, 5, 15, 5, 7, 5, 23, 5, 107, 5,
      7, 5, 22, 5, 26, 5, 7, 5, 35, 5, 11, 5, 7, 5, 4, 5, 14, 5, 7, 5, 11, 5,
      42, 5, 7, 5, 6, 5, 39, 5, 7, 5, 2, 5, 15, 5, 7, 5, 8, 5, 11, 5, 7, 5,
      59, 5, 10, 5, 7, 5, 11, 5, 8, 5, 7, 5, 6, 5, 95, 5, 7, 5, 15, 5, 87, 5,
      7, 5, 10, 5, 11, 5, 7, 5, 4, 5, 15, 5, 7, 5, 11, 5, 12, 5])
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem witnesses_7029 : ∀ p, 7029 ≤ p → p < 7157 → HasWitness p :=
  witnessInterval (entries := [7, 5, 159, 5, 27, 5, 7, 5, 63, 5, 16, 5, 7, 5, 22, 5, 11, 5, 7, 5, 15, 5,
      23, 5, 7, 5, 11, 5, 18, 5, 7, 5, 47, 5, 15, 5, 7, 5, 75, 5, 6, 5, 7, 5,
      23, 5, 11, 5, 7, 5, 10, 5, 147, 5, 7, 5, 11, 5, 39, 5, 7, 5, 15, 5, 83, 5,
      7, 5, 95, 5, 63, 5, 7, 5, 2, 5, 11, 5, 7, 5, 4, 5, 27, 5, 7, 5, 11, 5,
      23, 5, 7, 5, 4, 5, 35, 5, 7, 5, 20, 5, 6, 5, 7, 5, 15, 5, 11, 5, 7, 5,
      23, 5, 75, 5, 7, 5, 11, 5, 15, 5, 7, 5, 4, 5, 47, 5, 7, 5])
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem witnesses_7157 : ∀ p, 7157 ≤ p → p < 7285 → HasWitness p :=
  witnessInterval (entries := [35, 5, 50, 5, 7, 5, 27, 5, 11, 5, 7, 5, 135, 5, 143, 5, 7, 5, 11, 5, 2, 5,
      7, 5, 87, 5, 23, 5, 7, 5, 8, 5, 15, 5, 7, 5, 22, 5, 11, 5, 7, 5, 47, 5,
      39, 5, 7, 5, 11, 5, 2, 5, 7, 5, 10, 5, 8, 5, 7, 5, 15, 5, 4, 5, 7, 5,
      63, 5, 11, 5, 7, 5, 4, 5, 15, 5, 7, 5, 11, 5, 10, 5, 7, 5, 27, 5, 8, 5,
      7, 5, 2, 5, 23, 5, 7, 5, 20, 5, 11, 5, 7, 5, 15, 5, 107, 5, 7, 5, 11, 5,
      27, 5, 7, 5, 23, 5, 15, 5, 7, 5, 39, 5, 59, 5, 7, 5, 30, 5])
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem witnesses_7285 : ∀ p, 7285 ≤ p → p < 7413 → HasWitness p :=
  witnessInterval (entries := [11, 5, 7, 5, 75, 5, 47, 5, 7, 5, 11, 5, 10, 5, 7, 5, 15, 5, 135, 5, 7, 5,
      28, 5, 14, 5, 7, 5, 143, 5, 11, 5, 7, 5, 27, 5, 4, 5, 7, 5, 11, 5, 35, 5,
      7, 5, 4, 5, 2, 5, 7, 5, 23, 5, 83, 5, 7, 5, 15, 5, 11, 5, 7, 5, 56, 5,
      16, 5, 7, 5, 11, 5, 15, 5, 7, 5, 35, 5, 75, 5, 7, 5, 107, 5, 4, 5, 7, 5,
      147, 5, 11, 5, 7, 5, 95, 5, 23, 5, 7, 5, 11, 5, 167, 5, 7, 5, 39, 5, 12, 5,
      7, 5, 27, 5, 15, 5, 7, 5, 23, 5, 11, 5, 7, 5, 63, 5, 10, 5])
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem witnesses_7413 : ∀ p, 7413 ≤ p → p < 7541 → HasWitness p :=
  witnessInterval (entries := [7, 5, 11, 5, 10, 5, 7, 5, 83, 5, 27, 5, 7, 5, 15, 5, 35, 5, 7, 5, 12, 5,
      11, 5, 7, 5, 87, 5, 15, 5, 7, 5, 11, 5, 23, 5, 7, 5, 4, 5, 59, 5, 7, 5,
      2, 5, 10, 5, 7, 5, 35, 5, 11, 5, 7, 5, 15, 5, 63, 5, 7, 5, 11, 5, 8, 5,
      7, 5, 16, 5, 15, 5, 7, 5, 10, 5, 4, 5, 7, 5, 119, 5, 11, 5, 7, 5, 20, 5,
      27, 5, 7, 5, 11, 5, 2, 5, 7, 5, 15, 5, 23, 5, 7, 5, 8, 5, 147, 5, 7, 5,
      18, 5, 11, 5, 7, 5, 6, 5, 35, 5, 7, 5, 11, 5, 18, 5, 7, 5])
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem witnesses_7541 : ∀ p, 7541 ≤ p → p < 7669 → HasWitness p :=
  witnessInterval (entries := [4, 5, 39, 5, 7, 5, 2, 5, 16, 5, 7, 5, 15, 5, 11, 5, 7, 5, 14, 5, 44, 5,
      7, 5, 11, 5, 15, 5, 7, 5, 135, 5, 12, 5, 7, 5, 2, 5, 23, 5, 7, 5, 2, 5,
      11, 5, 7, 5, 10, 5, 16, 5, 7, 5, 11, 5, 143, 5, 7, 5, 23, 5, 30, 5, 7, 5,
      12, 5, 15, 5, 7, 5, 47, 5, 11, 5, 7, 5, 39, 5, 10, 5, 7, 5, 11, 5, 59, 5,
      7, 5, 27, 5, 35, 5, 7, 5, 15, 5, 16, 5, 7, 5, 2, 5, 11, 5, 7, 5, 16, 5,
      15, 5, 7, 5, 11, 5, 27, 5, 7, 5, 95, 5, 159, 5, 7, 5, 23, 5])
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem witnesses_7669 : ∀ p, 7669 ≤ p → p < 7797 → HasWitness p :=
  witnessInterval (entries := [10, 5, 7, 5, 8, 5, 11, 5, 7, 5, 15, 5, 4, 5, 7, 5, 11, 5, 8, 5, 7, 5,
      10, 5, 15, 5, 7, 5, 87, 5, 14, 5, 7, 5, 2, 5, 11, 5, 7, 5, 27, 5, 23, 5,
      7, 5, 11, 5, 8, 5, 7, 5, 15, 5, 2, 5, 7, 5, 28, 5, 119, 5, 7, 5, 23, 5,
      11, 5, 7, 5, 143, 5, 14, 5, 7, 5, 11, 5, 123, 5, 7, 5, 47, 5, 8, 5, 7, 5,
      8, 5, 14, 5, 7, 5, 15, 5, 11, 5, 7, 5, 35, 5, 39, 5, 7, 5, 11, 5, 15, 5,
      7, 5, 63, 5, 87, 5, 7, 5, 27, 5, 4, 5, 7, 5, 2, 5, 11, 5])
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem witnesses_7797 : ∀ p, 7797 ≤ p → p < 7925 → HasWitness p :=
  witnessInterval (entries := [7, 5, 23, 5, 59, 5, 7, 5, 11, 5, 75, 5, 7, 5, 147, 5, 27, 5, 7, 5, 2, 5,
      15, 5, 7, 5, 20, 5, 11, 5, 7, 5, 6, 5, 83, 5, 7, 5, 11, 5, 35, 5, 7, 5,
      4, 5, 23, 5, 7, 5, 15, 5, 95, 5, 7, 5, 10, 5, 11, 5, 7, 5, 59, 5, 15, 5,
      7, 5, 11, 5, 60, 5, 7, 5, 35, 5, 28, 5, 7, 5, 2, 5, 6, 5, 7, 5, 30, 5,
      11, 5, 7, 5, 15, 5, 27, 5, 7, 5, 11, 5, 107, 5, 7, 5, 6, 5, 15, 5, 7, 5,
      10, 5, 23, 5, 7, 5, 83, 5, 11, 5, 7, 5, 14, 5, 179, 5, 7, 5])
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem witnesses_7925 : ∀ p, 7925 ≤ p → p < 8053 → HasWitness p :=
  witnessInterval (entries := [11, 5, 10, 5, 7, 5, 15, 5, 8, 5, 7, 5, 2, 5, 35, 5, 7, 5, 27, 5, 11, 5,
      7, 5, 10, 5, 26, 5, 7, 5, 11, 5, 147, 5, 7, 5, 39, 5, 2, 5, 7, 5, 63, 5,
      27, 5, 7, 5, 15, 5, 11, 5, 7, 5, 159, 5, 47, 5, 7, 5, 11, 5, 15, 5, 7, 5,
      123, 5, 20, 5, 7, 5, 23, 5, 39, 5, 7, 5, 107, 5, 11, 5, 7, 5, 6, 5, 10, 5,
      7, 5, 11, 5, 8, 5, 7, 5, 27, 5, 143, 5, 7, 5, 47, 5, 15, 5, 7, 5, 59, 5,
      11, 5, 7, 5, 4, 5, 23, 5, 7, 5, 11, 5, 27, 5, 7, 5, 167, 5])
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem witnesses_8053 : ∀ p, 8053 ≤ p → p < 8181 → HasWitness p :=
  witnessInterval (entries := [18, 5, 7, 5, 15, 5, 6, 5, 7, 5, 23, 5, 11, 5, 7, 5, 36, 5, 15, 5, 7, 5,
      11, 5, 83, 5, 7, 5, 30, 5, 119, 5, 7, 5, 2, 5, 6, 5, 7, 5, 2, 5, 11, 5,
      7, 5, 15, 5, 24, 5, 7, 5, 11, 5, 23, 5, 7, 5, 6, 5, 15, 5, 7, 5, 8, 5,
      47, 5, 7, 5, 2, 5, 11, 5, 7, 5, 23, 5, 95, 5, 7, 5, 11, 5, 159, 5, 7, 5,
      15, 5, 35, 5, 7, 5, 2, 5, 59, 5, 7, 5, 63, 5, 11, 5, 7, 5, 83, 5, 14, 5,
      7, 5, 11, 5, 8, 5, 7, 5, 14, 5, 23, 5, 7, 5, 27, 5, 14, 5])
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem witnesses_8181 : ∀ p, 8181 ≤ p → p < 8309 → HasWitness p :=
  witnessInterval (entries := [7, 5, 15, 5, 11, 5, 7, 5, 39, 5, 16, 5, 7, 5, 11, 5, 15, 5, 7, 5, 119, 5,
      27, 5, 7, 5, 59, 5, 6, 5, 7, 5, 87, 5, 11, 5, 7, 5, 20, 5, 34, 5, 7, 5,
      11, 5, 39, 5, 7, 5, 6, 5, 2, 5, 7, 5, 8, 5, 15, 5, 7, 5, 12, 5, 11, 5,
      7, 5, 147, 5, 75, 5, 7, 5, 11, 5, 47, 5, 7, 5, 23, 5, 20, 5, 7, 5, 15, 5,
      36, 5, 7, 5, 2, 5, 11, 5, 7, 5, 35, 5, 15, 5, 7, 5, 11, 5, 18, 5, 7, 5,
      4, 5, 32, 5, 7, 5, 10, 5, 87, 5, 7, 5, 39, 5, 11, 5, 7, 5])
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem witnesses_8309 : ∀ p, 8309 ≤ p → p < 8437 → HasWitness p :=
  witnessInterval (entries := [15, 5, 14, 5, 7, 5, 11, 5, 20, 5, 7, 5, 107, 5, 15, 5, 7, 5, 23, 5, 10, 5,
      7, 5, 27, 5, 11, 5, 7, 5, 63, 5, 39, 5, 7, 5, 11, 5, 35, 5, 7, 5, 15, 5,
      2, 5, 7, 5, 123, 5, 27, 5, 7, 5, 8, 5, 11, 5, 7, 5, 6, 5, 23, 5, 7, 5,
      11, 5, 20, 5, 7, 5, 35, 5, 167, 5, 7, 5, 8, 5, 4, 5, 7, 5, 15, 5, 11, 5,
      7, 5, 75, 5, 63, 5, 7, 5, 11, 5, 15, 5, 7, 5, 27, 5, 95, 5, 7, 5, 39, 5,
      4, 5, 7, 5, 38, 5, 11, 5, 7, 5, 16, 5, 6, 5, 7, 5, 11, 5])
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem witnesses_8437 : ∀ p, 8437 ≤ p → p < 8565 → HasWitness p :=
  witnessInterval (entries := [23, 5, 7, 5, 47, 5, 8, 5, 7, 5, 10, 5, 15, 5, 7, 5, 159, 5, 11, 5, 7, 5,
      23, 5, 6, 5, 7, 5, 11, 5, 18, 5, 7, 5, 87, 5, 75, 5, 7, 5, 15, 5, 123, 5,
      7, 5, 35, 5, 11, 5, 7, 5, 27, 5, 15, 5, 7, 5, 11, 5, 59, 5, 7, 5, 14, 5,
      23, 5, 7, 5, 95, 5, 135, 5, 7, 5, 22, 5, 11, 5, 7, 5, 15, 5, 10, 5, 7, 5,
      11, 5, 2, 5, 7, 5, 39, 5, 15, 5, 7, 5, 2, 5, 4, 5, 7, 5, 38, 5, 11, 5,
      7, 5, 167, 5, 35, 5, 7, 5, 11, 5, 87, 5, 7, 5, 15, 5, 8, 5])
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem witnesses_8565 : ∀ p, 8565 ≤ p → p < 8693 → HasWitness p :=
  witnessInterval (entries := [7, 5, 27, 5, 23, 5, 7, 5, 2, 5, 11, 5, 7, 5, 47, 5, 46, 5, 7, 5, 11, 5,
      63, 5, 7, 5, 23, 5, 27, 5, 7, 5, 2, 5, 14, 5, 7, 5, 15, 5, 11, 5, 7, 5,
      4, 5, 159, 5, 7, 5, 11, 5, 15, 5, 7, 5, 75, 5, 10, 5, 7, 5, 22, 5, 10, 5,
      7, 5, 179, 5, 11, 5, 7, 5, 107, 5, 24, 5, 7, 5, 11, 5, 32, 5, 7, 5, 83, 5,
      35, 5, 7, 5, 23, 5, 15, 5, 7, 5, 8, 5, 11, 5, 7, 5, 26, 5, 27, 5, 7, 5,
      11, 5, 8, 5, 7, 5, 6, 5, 39, 5, 7, 5, 15, 5, 4, 5, 7, 5])
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem witnesses_8693 : ∀ p, 8693 ≤ p → p < 8821 → HasWitness p :=
  witnessInterval (entries := [2, 5, 11, 5, 7, 5, 6, 5, 15, 5, 7, 5, 11, 5, 10, 5, 7, 5, 63, 5, 8, 5,
      7, 5, 47, 5, 34, 5, 7, 5, 23, 5, 11, 5, 7, 5, 15, 5, 16, 5, 7, 5, 11, 5,
      2, 5, 7, 5, 4, 5, 15, 5, 7, 5, 18, 5, 27, 5, 7, 5, 18, 5, 11, 5, 7, 5,
      39, 5, 14, 5, 7, 5, 11, 5, 23, 5, 7, 5, 15, 5, 63, 5, 7, 5, 135, 5, 26, 5,
      7, 5, 18, 5, 11, 5, 7, 5, 23, 5, 119, 5, 7, 5, 11, 5, 39, 5, 7, 5, 27, 5,
      8, 5, 7, 5, 12, 5, 47, 5, 7, 5, 15, 5, 11, 5, 7, 5, 20, 5])
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem witnesses_8821 : ∀ p, 8821 ≤ p → p < 8949 → HasWitness p :=
  witnessInterval (entries := [6, 5, 7, 5, 11, 5, 15, 5, 7, 5, 26, 5, 23, 5, 7, 5, 30, 5, 10, 5, 7, 5,
      75, 5, 11, 5, 7, 5, 50, 5, 107, 5, 7, 5, 11, 5, 35, 5, 7, 5, 6, 5, 8, 5,
      7, 5, 12, 5, 15, 5, 7, 5, 39, 5, 11, 5, 7, 5, 27, 5, 167, 5, 7, 5, 11, 5,
      28, 5, 7, 5, 35, 5, 20, 5, 7, 5, 15, 5, 23, 5, 7, 5, 59, 5, 11, 5, 7, 5,
      119, 5, 15, 5, 7, 5, 11, 5, 75, 5, 7, 5, 23, 5, 2, 5, 7, 5, 159, 5, 4, 5,
      7, 5, 18, 5, 11, 5, 7, 5, 15, 5, 6, 5, 7, 5, 11, 5, 47, 5])
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem witnesses_8949 : ∀ p, 8949 ≤ p → p < 9077 → HasWitness p :=
  witnessInterval (entries := [7, 5, 10, 5, 15, 5, 7, 5, 27, 5, 35, 5, 7, 5, 12, 5, 11, 5, 7, 5, 10, 5,
      16, 5, 7, 5, 11, 5, 95, 5, 7, 5, 15, 5, 27, 5, 7, 5, 23, 5, 179, 5, 7, 5,
      35, 5, 11, 5, 7, 5, 6, 5, 4, 5, 7, 5, 11, 5, 8, 5, 7, 5, 6, 5, 28, 5,
      7, 5, 143, 5, 59, 5, 7, 5, 15, 5, 11, 5, 7, 5, 14, 5, 23, 5, 7, 5, 11, 5,
      15, 5, 7, 5, 6, 5, 8, 5, 7, 5, 167, 5, 16, 5, 7, 5, 23, 5, 11, 5, 7, 5,
      34, 5, 27, 5, 7, 5, 11, 5, 20, 5, 7, 5, 95, 5, 87, 5, 7, 5])
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem witnesses_9077 : ∀ p, 9077 ≤ p → p < 9205 → HasWitness p :=
  witnessInterval (entries := [59, 5, 15, 5, 7, 5, 63, 5, 11, 5, 7, 5, 123, 5, 14, 5, 7, 5, 11, 5, 23, 5,
      7, 5, 39, 5, 8, 5, 7, 5, 15, 5, 16, 5, 7, 5, 27, 5, 11, 5, 7, 5, 23, 5,
      15, 5, 7, 5, 11, 5, 10, 5, 7, 5, 47, 5, 2, 5, 7, 5, 8, 5, 27, 5, 7, 5,
      83, 5, 11, 5, 7, 5, 15, 5, 6, 5, 7, 5, 11, 5, 2, 5, 7, 5, 14, 5, 15, 5,
      7, 5, 179, 5, 107, 5, 7, 5, 10, 5, 11, 5, 7, 5, 135, 5, 16, 5, 7, 5, 11, 5,
      2, 5, 7, 5, 15, 5, 59, 5, 7, 5, 35, 5, 6, 5, 7, 5, 2, 5])
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem witnesses_9205 : ∀ p, 9205 ≤ p → p < 9333 → HasWitness p :=
  witnessInterval (entries := [11, 5, 7, 5, 10, 5, 123, 5, 7, 5, 11, 5, 27, 5, 7, 5, 4, 5, 47, 5, 7, 5,
      22, 5, 23, 5, 7, 5, 15, 5, 11, 5, 7, 5, 16, 5, 30, 5, 7, 5, 11, 5, 15, 5,
      7, 5, 23, 5, 39, 5, 7, 5, 20, 5, 95, 5, 7, 5, 119, 5, 11, 5, 7, 5, 27, 5,
      147, 5, 7, 5, 11, 5, 42, 5, 7, 5, 6, 5, 2, 5, 7, 5, 75, 5, 15, 5, 7, 5,
      2, 5, 11, 5, 7, 5, 35, 5, 143, 5, 7, 5, 11, 5, 83, 5, 7, 5, 26, 5, 135, 5,
      7, 5, 15, 5, 14, 5, 7, 5, 2, 5, 11, 5, 7, 5, 39, 5, 15, 5])
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem witnesses_9333 : ∀ p, 9333 ≤ p → p < 9461 → HasWitness p :=
  witnessInterval (entries := [7, 5, 11, 5, 8, 5, 7, 5, 10, 5, 8, 5, 7, 5, 27, 5, 14, 5, 7, 5, 95, 5,
      11, 5, 7, 5, 15, 5, 23, 5, 7, 5, 11, 5, 35, 5, 7, 5, 24, 5, 15, 5, 7, 5,
      2, 5, 167, 5, 7, 5, 23, 5, 11, 5, 7, 5, 83, 5, 10, 5, 7, 5, 11, 5, 8, 5,
      7, 5, 15, 5, 2, 5, 7, 5, 47, 5, 195, 5, 7, 5, 22, 5, 11, 5, 7, 5, 6, 5,
      4, 5, 7, 5, 11, 5, 23, 5, 7, 5, 10, 5, 18, 5, 7, 5, 10, 5, 20, 5, 7, 5,
      15, 5, 11, 5, 7, 5, 23, 5, 27, 5, 7, 5, 11, 5, 15, 5, 7, 5])
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem witnesses_9461 : ∀ p, 9461 ≤ p → p < 9589 → HasWitness p :=
  witnessInterval (entries := [16, 5, 2, 5, 7, 5, 12, 5, 35, 5, 7, 5, 2, 5, 11, 5, 7, 5, 4, 5, 39, 5,
      7, 5, 11, 5, 107, 5, 7, 5, 6, 5, 23, 5, 7, 5, 8, 5, 15, 5, 7, 5, 27, 5,
      11, 5, 7, 5, 75, 5, 20, 5, 7, 5, 11, 5, 63, 5, 7, 5, 10, 5, 179, 5, 7, 5,
      15, 5, 27, 5, 7, 5, 28, 5, 11, 5, 7, 5, 4, 5, 15, 5, 7, 5, 11, 5, 18, 5,
      7, 5, 16, 5, 83, 5, 7, 5, 39, 5, 23, 5, 7, 5, 147, 5, 11, 5, 7, 5, 15, 5,
      35, 5, 7, 5, 11, 5, 123, 5, 7, 5, 23, 5, 15, 5, 7, 5, 8, 5])
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem witnesses_9589 : ∀ p, 9589 ≤ p → p < 9717 → HasWitness p :=
  witnessInterval (entries := [87, 5, 7, 5, 107, 5, 11, 5, 7, 5, 59, 5, 6, 5, 7, 5, 11, 5, 27, 5, 7, 5,
      15, 5, 12, 5, 7, 5, 119, 5, 14, 5, 7, 5, 8, 5, 11, 5, 7, 5, 14, 5, 4, 5,
      7, 5, 11, 5, 47, 5, 7, 5, 63, 5, 8, 5, 7, 5, 23, 5, 30, 5, 7, 5, 15, 5,
      11, 5, 7, 5, 27, 5, 34, 5, 7, 5, 11, 5, 15, 5, 7, 5, 39, 5, 35, 5, 7, 5,
      10, 5, 6, 5, 7, 5, 47, 5, 11, 5, 7, 5, 10, 5, 23, 5, 7, 5, 11, 5, 12, 5,
      7, 5, 179, 5, 63, 5, 7, 5, 35, 5, 15, 5, 7, 5, 23, 5, 11, 5])
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem witnesses_9717 : ∀ p, 9717 ≤ p → p < 9845 → HasWitness p :=
  witnessInterval (entries := [7, 5, 4, 5, 10, 5, 7, 5, 11, 5, 143, 5, 7, 5, 75, 5, 10, 5, 7, 5, 15, 5,
      6, 5, 7, 5, 18, 5, 11, 5, 7, 5, 6, 5, 15, 5, 7, 5, 11, 5, 23, 5, 7, 5,
      87, 5, 27, 5, 7, 5, 10, 5, 36, 5, 7, 5, 59, 5, 11, 5, 7, 5, 15, 5, 30, 5,
      7, 5, 11, 5, 22, 5, 7, 5, 6, 5, 15, 5, 7, 5, 195, 5, 83, 5, 7, 5, 2, 5,
      11, 5, 7, 5, 35, 5, 4, 5, 7, 5, 11, 5, 8, 5, 7, 5, 15, 5, 23, 5, 7, 5,
      63, 5, 6, 5, 7, 5, 2, 5, 11, 5, 7, 5, 4, 5, 27, 5, 7, 5])
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem witnesses_9845 : ∀ p, 9845 ≤ p → p < 9973 → HasWitness p :=
  witnessInterval (entries := [11, 5, 87, 5, 7, 5, 6, 5, 119, 5, 7, 5, 8, 5, 16, 5, 7, 5, 15, 5, 11, 5,
      7, 5, 143, 5, 4, 5, 7, 5, 11, 5, 15, 5, 7, 5, 83, 5, 38, 5, 7, 5, 2, 5,
      23, 5, 7, 5, 27, 5, 11, 5, 7, 5, 39, 5, 4, 5, 7, 5, 11, 5, 48, 5, 7, 5,
      23, 5, 47, 5, 7, 5, 95, 5, 15, 5, 7, 5, 28, 5, 11, 5, 7, 5, 14, 5, 4, 5,
      7, 5, 11, 5, 39, 5, 7, 5, 10, 5, 123, 5, 7, 5, 15, 5, 4, 5, 7, 5, 75, 5,
      11, 5, 7, 5, 47, 5, 15, 5, 7, 5, 11, 5, 18, 5, 7, 5, 27, 5])
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem witnesses_9973 : ∀ p, 9973 ≤ p → p < 10001 → HasWitness p :=
  witnessInterval (entries := [12, 5, 7, 5, 23, 5, 35, 5, 7, 5, 135, 5, 11, 5, 7, 5, 15, 5, 195, 5, 7, 5,
      11, 5, 27, 5, 7, 5])
    (by decide) (by decide) (by decide) (by decide +kernel)

private theorem witnessTable : ∀ p, 501 ≤ p → p < 10001 → HasWitness p :=
  joinIntervals
    (joinIntervals
      (joinIntervals
        (joinIntervals
          (joinIntervals
            (joinIntervals
              (witnesses_501)
              (witnesses_629))
            (joinIntervals
              (witnesses_757)
              (witnesses_885)))
          (joinIntervals
            (joinIntervals
              (witnesses_1013)
              (witnesses_1141))
            (joinIntervals
              (witnesses_1269)
              (joinIntervals
                (witnesses_1397)
                (witnesses_1525)))))
        (joinIntervals
          (joinIntervals
            (joinIntervals
              (witnesses_1653)
              (witnesses_1781))
            (joinIntervals
              (witnesses_1909)
              (witnesses_2037)))
          (joinIntervals
            (joinIntervals
              (witnesses_2165)
              (witnesses_2293))
            (joinIntervals
              (witnesses_2421)
              (joinIntervals
                (witnesses_2549)
                (witnesses_2677))))))
      (joinIntervals
        (joinIntervals
          (joinIntervals
            (joinIntervals
              (witnesses_2805)
              (witnesses_2933))
            (joinIntervals
              (witnesses_3061)
              (witnesses_3189)))
          (joinIntervals
            (joinIntervals
              (witnesses_3317)
              (witnesses_3445))
            (joinIntervals
              (witnesses_3573)
              (joinIntervals
                (witnesses_3701)
                (witnesses_3829)))))
        (joinIntervals
          (joinIntervals
            (joinIntervals
              (witnesses_3957)
              (witnesses_4085))
            (joinIntervals
              (witnesses_4213)
              (joinIntervals
                (witnesses_4341)
                (witnesses_4469))))
          (joinIntervals
            (joinIntervals
              (witnesses_4597)
              (witnesses_4725))
            (joinIntervals
              (witnesses_4853)
              (joinIntervals
                (witnesses_4981)
                (witnesses_5109)))))))
    (joinIntervals
      (joinIntervals
        (joinIntervals
          (joinIntervals
            (joinIntervals
              (witnesses_5237)
              (witnesses_5365))
            (joinIntervals
              (witnesses_5493)
              (witnesses_5621)))
          (joinIntervals
            (joinIntervals
              (witnesses_5749)
              (witnesses_5877))
            (joinIntervals
              (witnesses_6005)
              (joinIntervals
                (witnesses_6133)
                (witnesses_6261)))))
        (joinIntervals
          (joinIntervals
            (joinIntervals
              (witnesses_6389)
              (witnesses_6517))
            (joinIntervals
              (witnesses_6645)
              (joinIntervals
                (witnesses_6773)
                (witnesses_6901))))
          (joinIntervals
            (joinIntervals
              (witnesses_7029)
              (witnesses_7157))
            (joinIntervals
              (witnesses_7285)
              (joinIntervals
                (witnesses_7413)
                (witnesses_7541))))))
      (joinIntervals
        (joinIntervals
          (joinIntervals
            (joinIntervals
              (witnesses_7669)
              (witnesses_7797))
            (joinIntervals
              (witnesses_7925)
              (witnesses_8053)))
          (joinIntervals
            (joinIntervals
              (witnesses_8181)
              (witnesses_8309))
            (joinIntervals
              (witnesses_8437)
              (joinIntervals
                (witnesses_8565)
                (witnesses_8693)))))
        (joinIntervals
          (joinIntervals
            (joinIntervals
              (witnesses_8821)
              (witnesses_8949))
            (joinIntervals
              (witnesses_9077)
              (joinIntervals
                (witnesses_9205)
                (witnesses_9333))))
          (joinIntervals
            (joinIntervals
              (witnesses_9461)
              (witnesses_9589))
            (joinIntervals
              (witnesses_9717)
              (joinIntervals
                (witnesses_9845)
                (witnesses_9973)))))))

/-- Every prime in the specified interval other than 811 has a witness. -/
theorem finite_witness : ∀ p : ℕ, 500 < p → p ≤ 10000 → p.Prime → p ≠ 811 →
    ∃ h : ℕ, 0 < h ∧ 2 * h ^ 2 ≤ p ∧ (p ^ 2 + 4 * h ^ 2).Prime := by
  intro p hlow hhigh
  exact witnessTable p (by omega) (by omega)

end GaussianSieve

theorem OMA.solution : OMA.R_oeis_a108393_R1_H2_R1.H1 := GaussianSieve.finite_witness
