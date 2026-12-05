import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H2_R1_H4_R1_H3_R2
import Mathlib

namespace R45H2Direct

private def g8Mask : Nat := 59186376
private def g16Mask : Nat := 0xcb94e332f53ae143a3b6933356490b
private def edgeBit (m i j : Nat) : Bool := m.testBit (j * (j - 1) / 2 + i)
private def symEdge (m i j : Nat) : Bool := if i < j then edgeBit m i j else edgeBit m j i

private def IsAuto (n m : Nat) (p : Fin n → Fin n) : Prop :=
  Function.Injective p ∧ ∀ i j : Fin n, i ≠ j → symEdge m (p i).val (p j).val = symEdge m i.val j.val

private def HasClique (r : Fin 8 → Fin 16 → Bool) : Prop :=
  ∃ (c : Bool) (s : Finset (Fin 8)) (t : Finset (Fin 16)),
    s.card + t.card = (if c then 4 else 5) ∧
    (∀ i ∈ s, ∀ j ∈ s, i < j → edgeBit g8Mask i.val j.val = c) ∧
    (∀ i ∈ t, ∀ j ∈ t, i < j → edgeBit g16Mask i.val j.val = c) ∧
    ∀ i ∈ s, ∀ j ∈ t, r i j = c

private def T_G16_LO : Nat := 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffeffffffffffffffffffffffffffffffffffffffffff7fff7ffffffbffff7efb7effffffffffffffffffffffffffffffffffffffffffffffffffbfffbfffbeffbefffffffffffffefffffffffffffffeffffffffffff7ffe7fffbffbbfff3efa3efffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffefffffffbffdfffdbfffffffbffdfffdbfffffffbff5fff5bfffffbfbff5efb5affffffffffffffffffffffffbfffbffffffffdfffffffdffffbffdbfbfbebdbefffffffbffdffedbfffffffbbfdfbedbfffffdfbff5ffc5bffbff9bbbf1eb81afffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffef7fefffffffffffffffffffffffffffff7ffffffffffff7fff7ffffffbffff7ef37efffffffdfffffffdffefffedffeff7edfffffffdfffffffdffafffadffaef7acfffffffdfffffefdffefffedffeff6edefffeffdef7fee7defafebadef2ee22cfffffff7fffffff7fffffff7fffff7f7fffffff77fff7ff7fffffff77ffe77f6fffffff3ffdfffd3dfffdff3dfdfd7d3fffffff37f5f7f53dfffdbf35f5e5352fffffff5fffffff5ffefffe5bfefb7e5fffffdf57fff7df5ffaffda53fae35a4fffffff1ffdffed1dfefdfe19fcf96c1efffedf16f5f6c51cfafc9a10f0e0000
private def T_G16_HI : Nat := 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffefffffffeffffffdfffffffdfffffffdeffffffdeeffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffeffeffffffffffffffdfffffffffffffffdfffffffffffffffdfffffffffefffefdeffffffffffffffffffff7fffffff7ffffffffffffffffffffffb7ffbeffb6ffafffffffff7fff7dfffff7feff7ff77cffffffdfff7fff5dffffb7debe7fb65caffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffdffefffffffffffffffffffffffffff7fff7ffffffffffffdfffbfffbfffbff79ff6fffffffffffffffffffffffffefffeffffffffffffffdffffffffffffeffdefeffffffffffffffffffffffeffef7fee7ff7ffd7fff7fdd7fbf7fbd6fbe779c66fffffffffffffffffffffffffffffffffffffffdffffdffdfffffffdefffcffcfffffbfffffffbdffffffbfffff7fbd7fffffbfdffffdbddbfffbbfdaff78bd4ffffffffffbfffbfffff7ffffebf7ebffffffffdffbfdfbdfffb7ff9eebb4eb8fffffbfff7bff39fffff7beff6b77287ff7ff97df73fd11dbf7b3969a6330000
private def T_B16_LO : Nat := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffdfffffffffffffffffffffff7ffffff77ff7ffffffffffffdfffffff7ffffff75ff7ffffffffffffffffffffffffffffefffffffffffffffffefffffffffffffefefffffffffffffffffffffffffffffefffffffffffffffffeffffdfffdfffdefedffffffffffffffffffffff7fffffef7fffffffffffffdfefffffff7fffffcf6fffffffffffffffffffff7f7ffff76f77f7fff7fff7ffd7eff7fd777df7f54765ffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffdfffffffffffffffbffffffffffdfffdbfffffbfffffffbfbfffffbfdffdffbd9ffffffffffffffffffffffffffffffffffffffffffffbdffbffffffdffffbdfdbffffffffffffffbfffff7ffffdf77db7ffffbffffffb9fbbffff3fdffdf31d93ffffffffffffffffffffffffffffefffffffffffffffffeffefffedffeffeecfffffffffffffffbffffffffffdffedbfffffbfffffffbfaffefdbeddfcfdac8dfffffffffbfffbffffffff7ffbffeb7ffffffffffbfbdbebfefffe5ffafbca4bfffefffefbfefbbefffe7f7ef9f66936f7feb7fef3fa93aaf6fc365cf0f00000
private def T_B16_HI : Nat := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fff7fffffffffbf7fff7fbfffffffffffffbfffffffffffffffbffffffffffffbffbbfffffffffffbffbbffffffffffffffbffffffffffffffdbffdffffffff7bff3bffffffffbf7bfd3bbdffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffff7fffffffffffffffffdfffdfffdfffdf7ffefffeff7eff7effdeffdebf5eff5e3fffffffffffffbfffffffffffffffbf7ffffffff7fbffbbf7fffffff7fbffbb77ffffffffffffbfffdfffdfffdffd9f7dfefffef77aff3af7deffdeb75afd1a35fffffffffffffffffffff7fffffff7fffffffffffffffffffffff7fffffff7fffffffffffffffffbfffff7fffffff7fbffffffff7fff7ffbfffff7bf7fff77bbffffefffffffafffffffe7ffffffa7ffffffeffffbffabffffdfe7dffbdfa3dfffffefffffffaffbffffe7fffffda7f9ffffefff7bff2bfbffdfe79f7bdd2399fffffffffffffffffdfff5fffdfff57fffffffffffefffeffdfff5fffdeff56ffffffffffffffffbddffd5ffddffd57bfefffeff7eef7eebdcffd4bf5cef542bffffefffffffaffffdffe5fffdffa57fffffeff7fbefabe7fddfe5d7f9cfa147fffeeffefffeaffaddfec5feddfc8578fefeeef67aee2ae2dcdec49658cc0000
private def T_TRIG_LO : Nat := 0xff00ff00ff00f700ff00fb00f700f300ff00ff007f007700fb00fb0073007300ff00fb00fe00f200df00db00d600d200ef00eb006e006200cb00cb0042004200ff00fe00fe00f600bf00ba00b600b200fd00fc007c007400b900b80030003000ff00fa00fe00f2009f009a0096009200ed00e8006c0060008900880000000000ff00fd00bf00b500ff00f900b700b100fd00fd003d003500f900f90031003100df00d9009e009000df00d90096009000cd00c9000c000000c900c90000000000bf00bc00be00b400bf00b800b600b000bd00bc003c003400b900b800300030009f0098009e0090009f009800960090008d0088000c0000008900880000000000ff00f700ff00f700df00d300d700d3007f0077007f0077005b00530053005300ef00e300ee00e200cf00c300c600c2006f0063006e0062004b00430042004200ef00e600ee00e6008f008200860082006d0064006c0064000900000000000000ef00e200ee00e2008f008200860082006d0060006c00600009000000000000007f0075003f0035005f005100170011007d0075003d00350059005100110011004f0041000e0000004f004100060000004d0041000c00000049004100000000002f0024002e0024000f000000060000002d0024002c00240009000000000000000f0000000e0000000f000000060000000d0000000c0000000900000000000000
private def T_TRIG_HI : Nat := 0xffffffffffffdffeffff7feffff65fe6ffffddfeffffddfeaffb0deaaff20de2ffffffcff7dfd7cebff73fc7b7d617c6ffffddcef7dfd5ceaff30dc2a7d205c2ffffffffffffdffe7eef7eef7ee65ee6fd7fdd7efd7fdd7e2c6b0c6a2c620c62f57ff54ff55fd54e3467344734461446f57fd54ef55fd54e2463044224420442ffff7bfde7df43dcffff7bede7d643c4effb49f8e7db41d8affb09e8a7d201c0ffff7bcde7df43ccbff73bc5a7d603c4effb49c8e7db41c8aff309c0a7d201c0ffbb7bb9e79b43987eab7aa966824280ed3b4938e51b41182c2b082824020000f53b7109e51b41083423300124020000e53b4108e51b41082423000024020000ffffffffdebfdebeffff7fefdeb65ea6ff7ddd7cde3ddc3caf790d688e300c20bbf7bbc792979286bbf73bc792961286bb75994492159004ab71094082100000febffebfdebfdebe7eaf7eaf5ea65ea6fc3ddc3cdc3ddc3c2c290c280c200c20b037b007901790063027300710061006b0359004901590042021000000000000fbfd7bfdc29d429cfbfd7bedc2944284eb794978c2194018ab79096882100000bbf53bc582950284bbf53bc582940284ab71094082110000ab71094082100000fab97ab9c29942987aa97aa942804280e8394838c01940182829082800000000b0313001801100003021300100000000a0310000801100002021000000000000
private def T_TRIB_LO : Nat := 0xffffffffffffefafffff7f5ffdf76d07ffff9fffffff8fafffff1f5ffdf70d07ffffbfbfffffafaffdf53d15fdf52d05f7fd97bdf7fd87adf5f51515f5f50505ffff7f7fdff34f23ffff7f5fddf34d03dffb1f7bdff30f23dffb1f5bddf30d0377ff373f57f3072375f5351555f1050157f9173957f1072155f1151155f10501ffffffffefefefafeeff6e5fece76c07f7ed97ede7ed87ade6ed064de4e50405ffffbfbfefefafafecf52c15ece52c05f7ed97ade7ed87ade4e50405e4e50405fb7e7b7ecb624b22ea7e6a5ec8624802d3681368c3600320c2680248c0600000737e333e43620322607420144060000053681328436003204060000040600000fffffffff9ffe9affedf7e5ff8d76807fedb9edbf8db888bfedb1e5bf8d30803bfbebfbeb9bea9aebc943c14b8942804b6989698b0988088b4901410b0900000ffff7f7fd9f34923fedf7e5fd8d34803dedb1e5bd8d30803dedb1e5bd8d3080337be373e11b20122349434141090000016981618109000001490141010900000fbfefbfee9eee9aeeade6a5ee8c66806f2c892c8e0c88088e2c80248e0c00000bbbebbbea9aea9aea8942814a8842804b2889288a0888088a0800000a0800000fb7e7b7ec9624922ea5e6a5ec8424802d2481248c0400000c2480248c0400000333e333e01220122201420140000000012081208000000000000000000000000
private def T_TRIB_HI : Nat := 0xff00ff00ff007f00ff00bf00ff003f00ff00bf00ef002f00df009f00cf000f00ff00ff00fb007b00fd00bd00f9003900bf00bf00ab002b009d009d0089000900ff00f700fd007500fd00b500fd003500df009700cd000500dd009500cd000500fe00f600f8007000fc00b400f80030009e009600880000009c00940088000000ff00f7007f0077007f0037007f003700f700b700670027005700170047000700fe00f6007a0072007c00340078003000b600b600220022001400140000000000ff00f7007d0075007d0035007d003500d7009700450005005500150045000500fe00f600780070007c0034007800300096009600000000001400140000000000ff00fb00ef006b00df009b00cf000b00ff00bb00ef002b00df009b00cf000b00fb00fb00eb006b00d9009900c9000900bb00bb00ab002b009900990089000900fe00f200ec006000dc009000cc000000de009200cc000000dc009000cc000000fa00f200e8006000d8009000c80000009a009200880000009800900088000000ef00e3006f0063004f0003004f000300e700a300670023004700030047000300ea00e2006a0062004800000048000000a200a200220022000000000000000000ee00e2006c0060004c0000004c000000c6008200440000004400000044000000ea00e200680060004800000048000000820082000000000000000000000000
private def TF_R_LO : Nat := 0x8000800080008000800080008000800080008000800080008000800080008000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0008800880088008800880088008800880088008800880088008800880088008800cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff008080808080808080808080808080808080808080808080808080808080808080c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f08888888888888888888888888888888888888888888888888888888888888888ccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
private def TF_R_HI : Nat := 0xffff000000000000000000000000000000000000000000000000000000000000ffffffff00000000000000000000000000000000000000000000000000000000ffff0000ffff0000000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffff000000000000ffff00000000000000000000000000000000000000000000ffffffff00000000ffffffff0000000000000000000000000000000000000000ffff0000ffff0000ffff0000ffff000000000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffff0000000000000000000000000000ffff0000000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffff0000ffff00000000000000000000ffff0000ffff00000000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
private def TF_B_LO : Nat := 0x100010001000100010001000100010001000100010001000100010001000100030003000300030003000300030003000300030003000300030003000300030005000500050005000500050005000500050005000500050005000500050005000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f00110011001100110011001100110011001100110011001100110011001100110033003300330033003300330033003300330033003300330033003300330033005500550055005500550055005500550055005500550055005500550055005500ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff0101010101010101010101010101010101010101010101010101010101010101030303030303030303030303030303030303030303030303030303030303030305050505050505050505050505050505050505050505050505050505050505050f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f111111111111111111111111111111111111111111111111111111111111111133333333333333333333333333333333333333333333333333333333333333335555555555555555555555555555555555555555555555555555555555555555ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
private def TF_B_HI : Nat := 0xffff00000000000000000000000000000000000000000000000000000000ffffffff0000000000000000000000000000000000000000000000000000ffff0000ffff000000000000000000000000000000000000000000000000ffffffffffffffff00000000000000000000000000000000000000000000ffff000000000000ffff0000000000000000000000000000000000000000ffffffff00000000ffffffff000000000000000000000000000000000000ffff0000ffff0000ffff0000ffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff0000000000000000000000000000ffff0000000000000000000000000000ffff000000000000000000000000ffffffff000000000000000000000000ffffffff00000000000000000000ffff0000ffff00000000000000000000ffff0000ffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
private def SCAT_LO : Nat := 0x10001000100010000000000000000000000010001000100000000000000000001000000010001000000000000000000000000000100010000000000000000000100010000000100000000000000000000000100000001000000000000000000010000000000010000000000000000000000000000000100000000000000000001000100010000000000000000000000000001000100000000000000000000000100000001000000000000000000000000000000010000000000000000000000010001000000000000000000000000000000010000000000000000000000000001000000000000000000000000000000000000000000000000000000000000
private def SCAT_HI : Nat := 0x1000100010001000000000000000000000001000100010000000000000000000100000001000100000000000000000000000000010001000000000000000000010001000000010000000000000000000000010000000100000000000000000001000000000001000000000000000000000000000000010000000000000000000100010001000000000000000000000000000100010000000000000000000000010000000100000000000000000000000000000001000000000000000000000001000100000000000000000000000000000001000000000000000000000000000100000000000000000000000000000000000000000000
private def MASK_256 : Nat := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
private def MASK_128 : Nat := 0xffffffffffffffffffffffffffffffff
private def COL0_MASK : Nat := 0x00010001000100010001000100010001
private def M_GATHER : Nat := 0x800040002000100008000400020001
private def M_GATHER_REV : Nat := 0x200040008001000200040008001
private def M1_0 : Nat := 0xffffffffffffffffffffffffffffffff00000000000000000000000000000000
private def M0_0 : Nat := 0xffffffffffffffffffffffffffffffff
private def M1_1 : Nat := 0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000
private def M0_1 : Nat := 0xffffffffffffffff0000000000000000ffffffffffffffff
private def M1_2 : Nat := 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000
private def M0_2 : Nat := 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff
private def M1_3 : Nat := 0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000
private def M0_3 : Nat := 0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff
private def M1_4 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00
private def M0_4 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff
private def M1_5 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
private def M0_5 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
private def M1_6 : Nat := 0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc
private def M0_6 : Nat := 0x3333333333333333333333333333333333333333333333333333333333333333
private def M1_7 : Nat := 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
private def M0_7 : Nat := 0x5555555555555555555555555555555555555555555555555555555555555555

private def lk16 (T idx : Nat) : Nat :=
  Nat.land (Nat.shiftRight T (Nat.shiftLeft idx 4)) 65535

private def nbrG16 (m : Nat) : Nat :=
  Nat.lor (lk16 T_G16_LO (Nat.land m 255)) (lk16 T_G16_HI (Nat.shiftRight m 8))

private def nbrB16 (m : Nat) : Nat :=
  Nat.lor (lk16 T_B16_LO (Nat.land m 255)) (lk16 T_B16_HI (Nat.shiftRight m 8))

private def crossStepG (lo hi bit hiMask fullMask acc : Nat) : Nat :=
  match Nat.beq (Nat.land lo bit) 0 with
  | true => acc
  | false =>
    let c := Nat.land hi hiMask
    match Nat.beq c 0 with
    | true => acc
    | false => Nat.lor acc (Nat.land fullMask (lk16 T_G16_HI c))

private def crossStepB (lo hi bit hiMask fullMask acc : Nat) : Nat :=
  match Nat.beq (Nat.land lo bit) 0 with
  | true => acc
  | false =>
    let c := Nat.land hi hiMask
    match Nat.beq c 0 with
    | true => acc
    | false => Nat.lor acc (Nat.land fullMask (lk16 T_B16_HI c))

private def triG16 (m : Nat) : Nat :=
  match Nat.beq (Nat.land m (Nat.sub m 1)) 0 with
  | true => 0
  | false =>
    let lo := Nat.land m 255
    let hi := Nat.shiftRight m 8
    let base := Nat.lor (lk16 T_TRIG_LO lo) (lk16 T_TRIG_HI hi)
    match Nat.beq lo 0 || Nat.beq hi 0 with
    | true => base
    | false => crossStepG lo hi 128 184 47130 (crossStepG lo hi 64 226 57900 (crossStepG lo hi 32 83 21330 (crossStepG lo hi 16 53 13732 (crossStepG lo hi 8 150 38593 (crossStepG lo hi 4 108 27729 (crossStepG lo hi 2 201 51617 (crossStepG lo hi 1 15 3854 (base))))))))

private def triB16 (m : Nat) : Nat :=
  match Nat.beq (Nat.land m (Nat.sub m 1)) 0 with
  | true => 0
  | false =>
    let lo := Nat.land m 255
    let hi := Nat.shiftRight m 8
    let base := Nat.lor (lk16 T_TRIB_LO lo) (lk16 T_TRIB_HI hi)
    match Nat.beq lo 0 || Nat.beq hi 0 with
    | true => base
    | false => crossStepB lo hi 128 71 18277 (crossStepB lo hi 64 29 7571 (crossStepB lo hi 32 172 44173 (crossStepB lo hi 16 202 51787 (crossStepB lo hi 8 105 26934 (crossStepB lo hi 4 147 37802 (crossStepB lo hi 2 54 13916 (crossStepB lo hi 1 240 61680 (base))))))))

private def getRow (X sh : Nat) : Nat := Nat.land (Nat.shiftRight X sh) 65535

private def gatherCol (X j : Nat) : Nat :=
  Nat.land (Nat.shiftRight (Nat.mul (Nat.land (Nat.shiftRight X j) COL0_MASK) M_GATHER) 112) 255

private def scatterBase (w : Nat) : Nat :=
  Nat.lor
    (Nat.land (Nat.shiftRight SCAT_LO (Nat.shiftLeft (Nat.land w 15) 7)) MASK_128)
    (Nat.land (Nat.shiftRight SCAT_HI (Nat.shiftLeft (Nat.shiftRight w 4) 7)) MASK_128)

private def scatterCol (w j : Nat) : Nat :=
  Nat.shiftLeft (scatterBase w) j

private def nib256 (T n : Nat) : Nat :=
  Nat.land (Nat.shiftRight T (Nat.shiftLeft n 8)) MASK_256

private def mustBit (v mask bit : Nat) : Nat :=
  match Nat.beq (Nat.land v mask) 0 with | true => bit | false => 0

private def gacStep (dc valid j R_mid B_mid : Nat) (acc : Option (Nat × Nat)) : Option (Nat × Nat) :=
  match acc with
  | none => none
  | some (R, B) =>
    match Nat.beq (Nat.land dc (Nat.shiftLeft 1 j)) 0 with
    | true => some (R, B)
    | false =>
      let rc := gatherCol R_mid j
      let bc := gatherCol B_mid j
      let v := Nat.land valid (Nat.land (Nat.land (nib256 TF_R_LO (Nat.land rc 15)) (nib256 TF_R_HI (Nat.shiftRight rc 4))) (Nat.land (nib256 TF_B_LO (Nat.land bc 15)) (nib256 TF_B_HI (Nat.shiftRight bc 4))))
      match Nat.beq v 0 with
      | true => none
      | false =>
        let nr := Nat.lor
          (Nat.lor (Nat.lor (mustBit v M0_0 128) (mustBit v M0_1 64)) (Nat.lor (mustBit v M0_2 32) (mustBit v M0_3 16)))
          (Nat.lor (Nat.lor (mustBit v M0_4 8) (mustBit v M0_5 4)) (Nat.lor (mustBit v M0_6 2) (mustBit v M0_7 1)))
        let nb := Nat.lor (Nat.lor (Nat.lor (mustBit v M1_0 128) (mustBit v M1_1 64)) (Nat.lor (mustBit v M1_2 32) (mustBit v M1_3 16))) (Nat.lor (Nat.lor (mustBit v M1_4 8) (mustBit v M1_5 4)) (Nat.lor (mustBit v M1_6 2) (mustBit v M1_7 1)))
        some (Nat.lor R (scatterCol nr j), Nat.lor B (scatterCol nb j))

private def edgeStep (dr mask shU shV R : Nat) (accB : Option Nat) : Option Nat :=
  match accB with
  | none => none
  | some B =>
    match Nat.beq (Nat.land dr mask) 0 with
    | true => some B
    | false =>
      let ru := getRow R shU
      let rv := getRow R shV
      let m := Nat.land ru rv
      match Nat.beq m 0 with
      | true => some B
      | false =>
        let nb := nbrG16 m
        match Nat.beq (Nat.land m nb) 0 with
        | false => none
        | true =>
          some (Nat.lor B (Nat.lor (Nat.shiftLeft (Nat.land nb rv) shU) (Nat.shiftLeft (Nat.land nb ru) shV)))

private def ind3Step (db mask shU shV shW B : Nat) (accR : Option Nat) : Option Nat :=
  match accR with
  | none => none
  | some R =>
    match Nat.beq (Nat.land db mask) 0 with
    | true => some R
    | false =>
      let bu := getRow B shU
      let bv := getRow B shV
      let bw := getRow B shW
      let buv := Nat.land bu bv
      let a3 := Nat.land buv bw
      match Nat.beq a3 0 with
      | true => some R
      | false =>
        let nb := nbrB16 a3
        match Nat.beq (Nat.land a3 nb) 0 with
        | false => none
        | true =>
          some (Nat.lor R
            (Nat.lor (Nat.shiftLeft (Nat.land nb (Nat.land bv bw)) shU)
              (Nat.lor (Nat.shiftLeft (Nat.land nb (Nat.land bu bw)) shV)
                       (Nat.shiftLeft (Nat.land nb buv) shW))))

private def triGStep (dr bit sh R B : Nat) : Nat :=
  match Nat.beq (Nat.land dr bit) 0 with
  | true => B
  | false => Nat.lor B (Nat.shiftLeft (triG16 (getRow R sh)) sh)

private def nonEdgeStep (db mask shU shV B R : Nat) : Nat :=
  match Nat.beq (Nat.land db mask) 0 with
  | true => R
  | false =>
    let bu := getRow B shU
    let bv := getRow B shV
    let m := Nat.land bu bv
    match Nat.beq (Nat.land m (Nat.sub m 1)) 0 with
    | true => R
    | false =>
      let tc := triB16 m
      Nat.lor R (Nat.lor (Nat.shiftLeft (Nat.land tc bv) shU) (Nat.shiftLeft (Nat.land tc bu) shV))

private def foldCols16 (D : Nat) : Nat :=
  let d1 := Nat.lor D (Nat.shiftRight D 64)
  let d2 := Nat.lor d1 (Nat.shiftRight d1 32)
  Nat.land (Nat.lor d2 (Nat.shiftRight d2 16)) 65535

private def dirtyRows (D : Nat) : Nat :=
  match Nat.beq D 0 with
  | true => 0
  | false =>
    let d1 := Nat.lor D (Nat.shiftRight D 8)
    let d2 := Nat.lor d1 (Nat.shiftRight d1 4)
    let d3 := Nat.lor d2 (Nat.shiftRight d2 2)
    let d4 := Nat.land (Nat.lor d3 (Nat.shiftRight d3 1)) COL0_MASK
    Nat.land (Nat.shiftRight (Nat.mul d4 M_GATHER_REV) 105) 255

private def sweepPacked (v1 vj dr db dc R0 B0 : Nat) : Option (Nat × Nat × Nat × Nat × Nat) :=
  match edgeStep dr 144 64 112 R0 (edgeStep dr 136 48 112 R0 (edgeStep dr 72 48 96 R0 (edgeStep dr 132 32 112 R0 (edgeStep dr 68 32 96 R0 (edgeStep dr 36 32 80 R0 (edgeStep dr 66 16 96 R0 (edgeStep dr 34 16 80 R0 (edgeStep dr 18 16 64 R0 (edgeStep dr 33 0 80 R0 (edgeStep dr 17 0 64 R0 (edgeStep dr 9 0 48 R0 (some B0)))))))))))) with
  | none => none
  | some B1 =>
  match ind3Step db 224 80 96 112 B0 (ind3Step db 112 64 80 96 B0 (ind3Step db 56 48 64 80 B0 (ind3Step db 28 32 48 64 B0 (ind3Step db 14 16 32 48 B0 (ind3Step db 193 0 96 112 B0 (ind3Step db 131 0 16 112 B0 (ind3Step db 7 0 16 32 B0 (some R0)))))))) with
  | none => none
  | some R1 =>
  let B2 := triGStep dr 128 112 R0 (triGStep dr 64 96 R0 (triGStep dr 32 80 R0 (triGStep dr 16 64 R0 (triGStep dr 8 48 R0 (triGStep dr 4 32 R0 (triGStep dr 2 16 R0 (triGStep dr 1 0 R0 (B1))))))))
  let R2 := nonEdgeStep db 192 96 112 B0 (nonEdgeStep db 160 80 112 B0 (nonEdgeStep db 96 80 96 B0 (nonEdgeStep db 80 64 96 B0 (nonEdgeStep db 48 64 80 B0 (nonEdgeStep db 40 48 80 B0 (nonEdgeStep db 24 48 64 B0 (nonEdgeStep db 20 32 64 B0 (nonEdgeStep db 12 32 48 B0 (nonEdgeStep db 130 16 112 B0 (nonEdgeStep db 10 16 48 B0 (nonEdgeStep db 6 16 32 B0 (nonEdgeStep db 129 0 112 B0 (nonEdgeStep db 65 0 96 B0 (nonEdgeStep db 5 0 32 B0 (nonEdgeStep db 3 0 16 B0 (R1))))))))))))))))
  match Nat.beq (Nat.land R2 B2) 0 with
  | false => none
  | true =>
    let dcMid := Nat.lor dc (foldCols16 (Nat.lor (Nat.xor R2 R0) (Nat.xor B2 B0)))
    match Nat.beq (Nat.land dcMid 254) 0 with
    | true =>
      let xR := Nat.xor R2 R0
      let xB := Nat.xor B2 B0
      some (dirtyRows xR, dirtyRows xB, 0, R2, B2)
    | false =>
      let gacRes := gacStep dcMid vj 7 R2 B2 (gacStep dcMid vj 6 R2 B2 (gacStep dcMid vj 5 R2 B2
        (gacStep dcMid vj 4 R2 B2 (gacStep dcMid vj 3 R2 B2 (gacStep dcMid vj 2 R2 B2 (gacStep dcMid v1 1 R2 B2 (some (R2, B2))))))))
      match gacRes with
      | none => none
      | some (Rf, Bf) =>
        match Nat.beq (Nat.land Rf Bf) 0 with
        | false => none
        | true =>
          let xR := Nat.xor Rf R0
          let xB := Nat.xor Bf B0
          some (dirtyRows xR, dirtyRows xB, Nat.land (foldCols16 (Nat.lor xR xB)) 254, Rf, Bf)

private def propPacked (v1 vj : Nat) : Nat → Nat → Nat → Nat → Nat → Nat → Option (Nat × Nat × Nat × Nat × Nat)
  | 0, dr, db, dc, R, B => some (dr, db, dc, R, B)
  | cap + 1, dr, db, dc, R, B =>
    match Nat.beq (Nat.lor dr (Nat.lor db dc)) 0 with
    | true => some (0, 0, 0, R, B)
    | false =>
      match sweepPacked v1 vj dr db dc R B with
      | none => none
      | some (dr2, db2, dc2, R2, B2) => propPacked v1 vj cap dr2 db2 dc2 R2 B2

private inductive BS where
  | mk (cur rem : Nat) (rest : List Nat)

private def bsByte : BS → Nat × BS
  | .mk cur rem rest =>
    match rem with
    | 0 =>
      match rest with
      | [] => (0, .mk 0 0 [])
      | c :: cs => (Nat.land c 255, .mk (Nat.shiftRight c 8) 31 cs)
    | r + 1 => (Nat.land cur 255, .mk (Nat.shiftRight cur 8) r rest)

private def checkPacked (v1 vj cap : Nat) : Nat → Nat → Nat → Nat → Nat → Nat → BS → Bool × BS
  | 0, _, _, _, _, _, bs => (false, bs)
  | depth + 1, dr, db, dc, R, B, bs =>
    match bsByte bs with
    | (tok, bs1) =>
      match tok with
      | 0 =>
        match propPacked v1 vj cap dr db dc R B with
        | none => (true, bs1)
        | some _ => (false, bs1)
      | v + 1 =>
        match decide (v < 128) with
        | false => (false, bs1)
        | true =>
          match propPacked v1 vj cap dr db dc R B with
          | none => (true, bs1)
          | some (dr2, db2, dc2, R2, B2) =>
            let i := Nat.shiftRight v 4
            let j := Nat.land v 15
            let vbit := Nat.shiftLeft 1 v
            let ib := Nat.shiftLeft 1 i
            let jb := Nat.land (Nat.shiftLeft 1 j) 254
            match checkPacked v1 vj cap depth (Nat.lor dr2 ib) db2 (Nat.lor dc2 jb) (Nat.lor R2 vbit) B2 bs1 with
            | (false, bs2) => (false, bs2)
            | (true, bs2) => checkPacked v1 vj cap depth dr2 (Nat.lor db2 ib) (Nat.lor dc2 jb) R2 (Nat.lor B2 vbit) bs2

private def ValidRB (r : Fin 8 → Fin 16 → Bool) (R B : Nat) : Prop :=
  R < 2 ^ 128 ∧ B < 2 ^ 128 ∧
  (∀ (i : Fin 8) (j : Fin 16), R.testBit (i.val * 16 + j.val) = true → r i j = true) ∧
  (∀ (i : Fin 8) (j : Fin 16), B.testBit (i.val * 16 + j.val) = true → r i j = false)

@[simp] private lemma testBit_lor (a b k : Nat) :
    (Nat.lor a b).testBit k = (a.testBit k || b.testBit k) := Nat.testBit_or a b k

@[simp] private lemma testBit_land (a b k : Nat) :
    (Nat.land a b).testBit k = (a.testBit k && b.testBit k) := Nat.testBit_and a b k

private lemma land_lt_pow2 (x : Nat) {y n : Nat} (hy : y < 2 ^ n) :
    Nat.land x y < 2 ^ n := Nat.and_lt_two_pow x hy

private lemma lor_lt_pow2 {x y n : Nat} (hx : x < 2 ^ n) (hy : y < 2 ^ n) :
    Nat.lor x y < 2 ^ n := Nat.or_lt_two_pow hx hy

private lemma pow2_mono {a b : Nat} (h : a ≤ b) : (2 : Nat) ^ a ≤ 2 ^ b :=
  Nat.pow_le_pow_right (by decide) h

private lemma symEdge_comm (m a b : Nat) (hne : a ≠ b) :
    symEdge m a b = symEdge m b a := by
  unfold symEdge
  rcases lt_or_gt_of_ne hne with h | h
  · have h2 : ¬ (b < a) := by omega
    simp [h, h2]
  · have h2 : ¬ (a < b) := by omega
    simp [h, h2]

private lemma card_triple {α : Type*} [DecidableEq α] {a b c : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : ({a, b, c} : Finset α).card = 3 := by
  rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]

private lemma hasClique_of_sym {r : Fin 8 → Fin 16 → Bool} (c : Bool)
    (s : Finset (Fin 8)) (t : Finset (Fin 16))
    (hc : s.card + t.card = (if c then 4 else 5))
    (hs : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → symEdge g8Mask i.val j.val = c)
    (ht : ∀ i ∈ t, ∀ j ∈ t, i ≠ j → symEdge g16Mask i.val j.val = c)
    (hst : ∀ i ∈ s, ∀ j ∈ t, r i j = c) : HasClique r := by
  refine ⟨c, s, t, hc, ?_, ?_, hst⟩
  · intro i hi j hj hij
    have h := hs i hi j hj (Fin.ne_of_lt hij)
    unfold symEdge at h
    simpa [hij] using h
  · intro i hi j hj hij
    have h := ht i hi j hj (Fin.ne_of_lt hij)
    unfold symEdge at h
    simpa [hij] using h

private lemma getRow_lt (X sh : Nat) : getRow X sh < 65536 :=
  land_lt_pow2 _ (n := 16) (by decide)

private lemma getRow_testBit (X : Nat) (u : Fin 8) (j : Fin 16) :
    (getRow X (u.val * 16)).testBit j.val = X.testBit (u.val * 16 + j.val) := by
  unfold getRow
  change ((X >>> (u.val * 16)) &&& (2 ^ 16 - 1)).testBit j.val = _
  rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one, decide_eq_true j.isLt,
      Bool.and_true, Nat.add_comm]

private lemma shiftRow_lt {m : Nat} (hm : m < 65536) (u : Fin 8) :
    Nat.shiftLeft m (u.val * 16) < 2 ^ 128 := by
  change m <<< (u.val * 16) < 2 ^ 128
  rw [Nat.shiftLeft_eq]
  calc m * 2 ^ (u.val * 16)
      < 2 ^ 16 * 2 ^ (u.val * 16) := Nat.mul_lt_mul_of_pos_right hm (by positivity)
    _ = 2 ^ (16 + u.val * 16) := (pow_add 2 16 _).symm
    _ ≤ 2 ^ 128 := pow2_mono (by have := u.isLt; omega)

private lemma shiftRow_testBit {m : Nat} (hm : m < 65536) (u i : Fin 8) (j : Fin 16)
    (h : (Nat.shiftLeft m (u.val * 16)).testBit (i.val * 16 + j.val) = true) :
    i = u ∧ m.testBit j.val = true := by
  change (m <<< (u.val * 16)).testBit (i.val * 16 + j.val) = true at h
  rw [Nat.shiftLeft_eq, Nat.testBit_mul_two_pow] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have hm' : m < 2 ^ 16 := hm
  have hlt16 : i.val * 16 + j.val - u.val * 16 < 16 := by
    by_contra hge
    have hfalse : m.testBit (i.val * 16 + j.val - u.val * 16) = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hm' (pow2_mono (by omega)))
    rw [h.2] at hfalse
    cases hfalse
  have hi : i.val = u.val := by have := j.isLt; omega
  have hj : i.val * 16 + j.val - u.val * 16 = j.val := by omega
  rw [hj] at h
  exact ⟨Fin.ext hi, h.2⟩

private lemma exists_bit_lt {n x : Nat} (hx : x < 2 ^ n) (h : Nat.beq x 0 = false) :
    ∃ p, p < n ∧ x.testBit p = true := by
  have hne : x ≠ 0 := Nat.ne_of_beq_eq_false h
  by_contra hall
  apply hne
  apply Nat.eq_of_testBit_eq
  intro w
  rw [Nat.zero_testBit]
  by_cases hw : w < n
  · cases htb : x.testBit w
    · rfl
    · exact absurd ⟨w, hw, htb⟩ hall
  · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (pow2_mono (by omega)))

private lemma validRB_lor_R {r : Fin 8 → Fin 16 → Bool} {R B X : Nat}
    (hv : ValidRB r R B) (hXlt : X < 2 ^ 128)
    (hX : ∀ (i : Fin 8) (j : Fin 16), X.testBit (i.val * 16 + j.val) = true → r i j = true) :
    ValidRB r (Nat.lor R X) B := by
  refine ⟨lor_lt_pow2 hv.1 hXlt, hv.2.1, ?_, hv.2.2.2⟩
  intro i j h
  rw [testBit_lor, Bool.or_eq_true] at h
  rcases h with h1 | h2
  · exact hv.2.2.1 i j h1
  · exact hX i j h2

private lemma validRB_lor_B {r : Fin 8 → Fin 16 → Bool} {R B X : Nat}
    (hv : ValidRB r R B) (hXlt : X < 2 ^ 128)
    (hX : ∀ (i : Fin 8) (j : Fin 16), X.testBit (i.val * 16 + j.val) = true → r i j = false) :
    ValidRB r R (Nat.lor B X) := by
  refine ⟨hv.1, lor_lt_pow2 hv.2.1 hXlt, hv.2.2.1, ?_⟩
  intro i j h
  rw [testBit_lor, Bool.or_eq_true] at h
  rcases h with h1 | h2
  · exact hv.2.2.2 i j h1
  · exact hX i j h2

private lemma validRB_conflict {r : Fin 8 → Fin 16 → Bool} {R B : Nat}
    (hv : ValidRB r R B) (hc : Nat.beq (Nat.land R B) 0 = false) : False := by
  have hlt : Nat.land R B < 2 ^ 128 := lt_of_le_of_lt Nat.and_le_left hv.1
  obtain ⟨p, hp, htb⟩ := exists_bit_lt hlt hc
  rw [testBit_land, Bool.and_eq_true] at htb
  let i : Fin 8 := ⟨p / 16, by omega⟩
  let j : Fin 16 := ⟨p % 16, by omega⟩
  have hp_eq : p = i.val * 16 + j.val := by dsimp [i, j]; omega
  rw [hp_eq] at htb
  have h1 := hv.2.2.1 i j htb.1
  have h2 := hv.2.2.2 i j htb.2
  rw [h1] at h2
  cases h2

private def checkLkNbr : Bool :=
  (List.range 256).all fun m =>
    (List.range 16).all fun j =>
      (!(lk16 T_G16_LO m).testBit j || (List.range 8).any fun k => m.testBit k && (k != j) && symEdge g16Mask k j) &&
      (!(lk16 T_G16_HI m).testBit j || (List.range 8).any fun k => m.testBit k && (8 + k != j) && symEdge g16Mask (8 + k) j) &&
      (!(lk16 T_B16_LO m).testBit j || (List.range 8).any fun k => m.testBit k && (k != j) && !symEdge g16Mask k j) &&
      (!(lk16 T_B16_HI m).testBit j || (List.range 8).any fun k => m.testBit k && (8 + k != j) && !symEdge g16Mask (8 + k) j)

private theorem checkLkNbr_ok : checkLkNbr = true := by decide +kernel

private def checkLkTri : Bool :=
  (List.range 256).all fun m =>
    (List.range 16).all fun j =>
      (!(lk16 T_TRIG_LO m).testBit j || (List.range 8).any fun a => m.testBit a && (j != a) && symEdge g16Mask a j &&
        (List.range 8).any fun b => m.testBit b && (a != b) && (j != b) && symEdge g16Mask a b && symEdge g16Mask b j) &&
      (!(lk16 T_TRIG_HI m).testBit j || (List.range 8).any fun a => m.testBit a && (j != 8 + a) && symEdge g16Mask (8 + a) j &&
        (List.range 8).any fun b => m.testBit b && (a != b) && (j != 8 + b) && symEdge g16Mask (8 + a) (8 + b) && symEdge g16Mask (8 + b) j) &&
      (!(lk16 T_TRIB_LO m).testBit j || (List.range 8).any fun a => m.testBit a && (j != a) && !symEdge g16Mask a j &&
        (List.range 8).any fun b => m.testBit b && (a != b) && (j != b) && !symEdge g16Mask a b && !symEdge g16Mask b j) &&
      (!(lk16 T_TRIB_HI m).testBit j || (List.range 8).any fun a => m.testBit a && (j != 8 + a) && !symEdge g16Mask (8 + a) j &&
        (List.range 8).any fun b => m.testBit b && (a != b) && (j != 8 + b) && !symEdge g16Mask (8 + a) (8 + b) && !symEdge g16Mask (8 + b) j)

private theorem checkLkTri_ok : checkLkTri = true := by decide +kernel

private lemma lk16_lt (T idx : Nat) : lk16 T idx < 65536 :=
  land_lt_pow2 _ (n := 16) (by decide)

private lemma lo_lt_256 (m : Nat) : Nat.land m 255 < 256 :=
  land_lt_pow2 m (n := 8) (by decide)

private lemma hi_lt_256 {m : Nat} (hm : m < 65536) : Nat.shiftRight m 8 < 256 := by
  change m >>> 8 < 256
  rw [Nat.shiftRight_eq_div_pow]
  omega

private lemma lo_testBit_eq (m : Nat) {k : Nat} (hk : k < 8) :
    (Nat.land m 255).testBit k = m.testBit k := by
  change (m &&& (2 ^ 8 - 1)).testBit k = _
  rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, decide_eq_true hk, Bool.and_true]

private lemma hi_testBit_eq (m k : Nat) :
    (Nat.shiftRight m 8).testBit k = m.testBit (8 + k) := by
  change (m >>> 8).testBit k = _
  rw [Nat.testBit_shiftRight]

private lemma lk_g16_hi_sound {hi : Nat} (hhi : hi < 256) (j : Fin 16)
    (h : (lk16 T_G16_HI hi).testBit j.val = true) :
    ∃ k, k < 8 ∧ hi.testBit k = true ∧ 8 + k ≠ j.val ∧ symEdge g16Mask (8 + k) j.val = true := by
  have hr := List.all_eq_true.mp (List.all_eq_true.mp checkLkNbr_ok hi (List.mem_range.mpr hhi)) j.val (List.mem_range.mpr j.isLt)
  simp only [Bool.and_eq_true] at hr
  have h2 := hr.1.1.2
  rw [h] at h2
  simp only [Bool.not_true, Bool.false_or, List.any_eq_true, List.mem_range, Bool.and_eq_true, bne_iff_ne] at h2
  obtain ⟨k, hk, hp⟩ := h2
  exact ⟨k, hk, hp.1.1, hp.1.2, hp.2⟩

private lemma lk_b16_hi_sound {hi : Nat} (hhi : hi < 256) (j : Fin 16)
    (h : (lk16 T_B16_HI hi).testBit j.val = true) :
    ∃ k, k < 8 ∧ hi.testBit k = true ∧ 8 + k ≠ j.val ∧ symEdge g16Mask (8 + k) j.val = false := by
  have hr := List.all_eq_true.mp (List.all_eq_true.mp checkLkNbr_ok hi (List.mem_range.mpr hhi)) j.val (List.mem_range.mpr j.isLt)
  simp only [Bool.and_eq_true] at hr
  have h2 := hr.2
  rw [h] at h2
  simp only [Bool.not_true, Bool.false_or, List.any_eq_true, List.mem_range, Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at h2
  obtain ⟨k, hk, hp⟩ := h2
  exact ⟨k, hk, hp.1.1, hp.1.2, hp.2⟩

private lemma nbrG16_sound {m : Nat} (hm : m < 65536) (j : Fin 16)
    (h : (nbrG16 m).testBit j.val = true) :
    ∃ a : Fin 16, m.testBit a.val = true ∧ a ≠ j ∧ symEdge g16Mask a.val j.val = true := by
  unfold nbrG16 at h
  rw [testBit_lor, Bool.or_eq_true] at h
  rcases h with h1 | h2
  · have hr := List.all_eq_true.mp (List.all_eq_true.mp checkLkNbr_ok _ (List.mem_range.mpr (lo_lt_256 m))) j.val (List.mem_range.mpr j.isLt)
    simp only [Bool.and_eq_true] at hr
    have hl := hr.1.1.1
    rw [h1] at hl
    simp only [Bool.not_true, Bool.false_or, List.any_eq_true, List.mem_range, Bool.and_eq_true, bne_iff_ne] at hl
    obtain ⟨k, hk, hp⟩ := hl
    have hk_tb := hp.1.1; rw [lo_testBit_eq m hk] at hk_tb
    exact ⟨⟨k, by omega⟩, hk_tb, fun he => hp.1.2 (congrArg Fin.val he), hp.2⟩
  · obtain ⟨k, hk, hkb, hkne, hke⟩ := lk_g16_hi_sound (hi_lt_256 hm) j h2
    rw [hi_testBit_eq] at hkb
    exact ⟨⟨8 + k, by omega⟩, hkb, fun he => hkne (congrArg Fin.val he), hke⟩

private lemma nbrB16_sound {m : Nat} (hm : m < 65536) (j : Fin 16)
    (h : (nbrB16 m).testBit j.val = true) :
    ∃ a : Fin 16, m.testBit a.val = true ∧ a ≠ j ∧ symEdge g16Mask a.val j.val = false := by
  unfold nbrB16 at h
  rw [testBit_lor, Bool.or_eq_true] at h
  rcases h with h1 | h2
  · have hr := List.all_eq_true.mp (List.all_eq_true.mp checkLkNbr_ok _ (List.mem_range.mpr (lo_lt_256 m))) j.val (List.mem_range.mpr j.isLt)
    simp only [Bool.and_eq_true] at hr
    have hl := hr.1.2
    rw [h1] at hl
    simp only [Bool.not_true, Bool.false_or, List.any_eq_true, List.mem_range, Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at hl
    obtain ⟨k, hk, hp⟩ := hl
    have hk_tb := hp.1.1; rw [lo_testBit_eq m hk] at hk_tb
    exact ⟨⟨k, by omega⟩, hk_tb, fun he => hp.1.2 (congrArg Fin.val he), hp.2⟩
  · obtain ⟨k, hk, hkb, hkne, hke⟩ := lk_b16_hi_sound (hi_lt_256 hm) j h2
    rw [hi_testBit_eq] at hkb
    exact ⟨⟨8 + k, by omega⟩, hkb, fun he => hkne (congrArg Fin.val he), hke⟩

private def TriProp (c : Bool) (m : Nat) (j : Fin 16) : Prop :=
  ∃ a b : Fin 16, a ≠ b ∧ j ≠ a ∧ j ≠ b ∧
    m.testBit a.val = true ∧ m.testBit b.val = true ∧
    symEdge g16Mask a.val b.val = c ∧ symEdge g16Mask a.val j.val = c ∧ symEdge g16Mask b.val j.val = c

private def checkCross (c : Bool) (u bit hiMask fullMask : Nat) : Bool :=
  decide (u < 8) && (bit == (1 <<< u)) && decide (hiMask < 256) && decide (fullMask < 65536) &&
  (List.range 8).all (fun k => !hiMask.testBit k || (symEdge g16Mask u (8 + k) == c)) &&
  (List.range 16).all (fun j => !fullMask.testBit j || ((j != u) && (symEdge g16Mask u j == c)))

private lemma land_pow2_ne_zero {x u : Nat} (h : Nat.beq (Nat.land x (1 <<< u)) 0 = false) :
    x.testBit u = true := by
  have hne : (x &&& (1 <<< u)) ≠ 0 := Nat.ne_of_beq_eq_false h
  cases hx : x.testBit u
  · exfalso; apply hne; apply Nat.eq_of_testBit_eq; intro w
    rw [Nat.zero_testBit, Nat.testBit_and, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
    by_cases hwu : u = w
    · subst hwu; simp [hx]
    · simp [hwu]
  · rfl

private lemma crossStepG_ok {m u bit hiMask fullMask acc : Nat}
    (hc : checkCross true u bit hiMask fullMask = true)
    (hacc : acc < 65536 ∧ ∀ j : Fin 16, acc.testBit j.val = true → TriProp true m j) :
    crossStepG (Nat.land m 255) (Nat.shiftRight m 8) bit hiMask fullMask acc < 65536 ∧
    ∀ j : Fin 16, (crossStepG (Nat.land m 255) (Nat.shiftRight m 8) bit hiMask fullMask acc).testBit j.val = true → TriProp true m j := by
  unfold checkCross at hc
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
  rcases hc with ⟨⟨⟨⟨⟨hu_lt, hbit_eq⟩, hhi_lt⟩, hfull_lt⟩, hhiM⟩, hfullM⟩
  subst hbit_eq
  unfold crossStepG
  cases hb1 : Nat.beq (Nat.land (Nat.land m 255) (1 <<< u)) 0 with
  | true => exact hacc
  | false =>
    dsimp only
    cases hb2 : Nat.beq (Nat.land (Nat.shiftRight m 8) hiMask) 0 with
    | true => exact hacc
    | false =>
      dsimp only
      refine ⟨lor_lt_pow2 (n := 16) hacc.1 (lt_of_le_of_lt Nat.and_le_left hfull_lt), ?_⟩
      intro j hj
      rw [testBit_lor, Bool.or_eq_true] at hj
      rcases hj with hja | hjnew
      · exact hacc.2 j hja
      · rw [testBit_land, Bool.and_eq_true] at hjnew
        have hfj := List.all_eq_true.mp hfullM j.val (List.mem_range.mpr j.isLt)
        rw [hjnew.1] at hfj
        simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hfj
        have hmu : m.testBit u = true := by
          have := land_pow2_ne_zero hb1
          rwa [lo_testBit_eq m hu_lt] at this
        have hc_lt : Nat.land (Nat.shiftRight m 8) hiMask < 256 :=
          lt_of_le_of_lt Nat.and_le_right hhi_lt
        obtain ⟨k, hk_lt, hkc, hkj, he_kj⟩ := lk_g16_hi_sound hc_lt j hjnew.2
        rw [testBit_land, Bool.and_eq_true, hi_testBit_eq] at hkc
        have hhk := List.all_eq_true.mp hhiM k (List.mem_range.mpr hk_lt)
        rw [hkc.2] at hhk
        simp only [Bool.not_true, Bool.false_or, beq_iff_eq] at hhk
        exact ⟨⟨u, by omega⟩, ⟨8 + k, by omega⟩,
          fun he => by have h := congrArg Fin.val he; dsimp at h; omega,
          fun he => hfj.1 (congrArg Fin.val he),
          fun he => hkj (congrArg Fin.val he).symm,
          hmu, hkc.1, hhk, hfj.2, he_kj⟩

private lemma crossStepB_ok {m u bit hiMask fullMask acc : Nat}
    (hc : checkCross false u bit hiMask fullMask = true)
    (hacc : acc < 65536 ∧ ∀ j : Fin 16, acc.testBit j.val = true → TriProp false m j) :
    crossStepB (Nat.land m 255) (Nat.shiftRight m 8) bit hiMask fullMask acc < 65536 ∧
    ∀ j : Fin 16, (crossStepB (Nat.land m 255) (Nat.shiftRight m 8) bit hiMask fullMask acc).testBit j.val = true → TriProp false m j := by
  unfold checkCross at hc
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
  rcases hc with ⟨⟨⟨⟨⟨hu_lt, hbit_eq⟩, hhi_lt⟩, hfull_lt⟩, hhiM⟩, hfullM⟩
  subst hbit_eq
  unfold crossStepB
  cases hb1 : Nat.beq (Nat.land (Nat.land m 255) (1 <<< u)) 0 with
  | true => exact hacc
  | false =>
    dsimp only
    cases hb2 : Nat.beq (Nat.land (Nat.shiftRight m 8) hiMask) 0 with
    | true => exact hacc
    | false =>
      dsimp only
      refine ⟨lor_lt_pow2 (n := 16) hacc.1 (lt_of_le_of_lt Nat.and_le_left hfull_lt), ?_⟩
      intro j hj
      rw [testBit_lor, Bool.or_eq_true] at hj
      rcases hj with hja | hjnew
      · exact hacc.2 j hja
      · rw [testBit_land, Bool.and_eq_true] at hjnew
        have hfj := List.all_eq_true.mp hfullM j.val (List.mem_range.mpr j.isLt)
        rw [hjnew.1] at hfj
        simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hfj
        have hmu : m.testBit u = true := by
          have := land_pow2_ne_zero hb1
          rwa [lo_testBit_eq m hu_lt] at this
        have hc_lt : Nat.land (Nat.shiftRight m 8) hiMask < 256 :=
          lt_of_le_of_lt Nat.and_le_right hhi_lt
        obtain ⟨k, hk_lt, hkc, hkj, he_kj⟩ := lk_b16_hi_sound hc_lt j hjnew.2
        rw [testBit_land, Bool.and_eq_true, hi_testBit_eq] at hkc
        have hhk := List.all_eq_true.mp hhiM k (List.mem_range.mpr hk_lt)
        rw [hkc.2] at hhk
        simp only [Bool.not_true, Bool.false_or, beq_iff_eq] at hhk
        exact ⟨⟨u, by omega⟩, ⟨8 + k, by omega⟩,
          fun he => by have h := congrArg Fin.val he; dsimp at h; omega,
          fun he => hfj.1 (congrArg Fin.val he),
          fun he => hkj (congrArg Fin.val he).symm,
          hmu, hkc.1, hhk, hfj.2, he_kj⟩

private lemma triG16_base_ok {m : Nat} (hm : m < 65536) :
    Nat.lor (lk16 T_TRIG_LO (Nat.land m 255)) (lk16 T_TRIG_HI (Nat.shiftRight m 8)) < 65536 ∧
    ∀ j : Fin 16, (Nat.lor (lk16 T_TRIG_LO (Nat.land m 255)) (lk16 T_TRIG_HI (Nat.shiftRight m 8))).testBit j.val = true → TriProp true m j := by
  refine ⟨lor_lt_pow2 (n := 16) (lk16_lt _ _) (lk16_lt _ _), ?_⟩
  intro j hj
  rw [testBit_lor, Bool.or_eq_true] at hj
  rcases hj with h1 | h2
  · have hr := List.all_eq_true.mp (List.all_eq_true.mp checkLkTri_ok _ (List.mem_range.mpr (lo_lt_256 m))) j.val (List.mem_range.mpr j.isLt)
    simp only [Bool.and_eq_true] at hr
    have hl := hr.1.1.1
    rw [h1] at hl
    simp only [Bool.not_true, Bool.false_or, List.any_eq_true, List.mem_range, Bool.and_eq_true, bne_iff_ne] at hl
    obtain ⟨a, ha_lt, ⟨⟨hma, hja⟩, he_aj⟩, b, hb_lt, ⟨⟨⟨hmb, hab⟩, hjb⟩, he_ab⟩, he_bj⟩ := hl
    rw [lo_testBit_eq m ha_lt] at hma
    rw [lo_testBit_eq m hb_lt] at hmb
    exact ⟨⟨a, by omega⟩, ⟨b, by omega⟩, fun h => hab (congrArg Fin.val h),
      fun h => hja (congrArg Fin.val h), fun h => hjb (congrArg Fin.val h), hma, hmb, he_ab, he_aj, he_bj⟩
  · have hr := List.all_eq_true.mp (List.all_eq_true.mp checkLkTri_ok _ (List.mem_range.mpr (hi_lt_256 hm))) j.val (List.mem_range.mpr j.isLt)
    simp only [Bool.and_eq_true] at hr
    have hl := hr.1.1.2
    rw [h2] at hl
    simp only [Bool.not_true, Bool.false_or, List.any_eq_true, List.mem_range, Bool.and_eq_true, bne_iff_ne] at hl
    obtain ⟨a, ha_lt, ⟨⟨hma, hja⟩, he_aj⟩, b, hb_lt, ⟨⟨⟨hmb, hab⟩, hjb⟩, he_ab⟩, he_bj⟩ := hl
    rw [hi_testBit_eq] at hma hmb
    exact ⟨⟨8 + a, by omega⟩, ⟨8 + b, by omega⟩,
      fun h => hab (by have hv := congrArg Fin.val h; dsimp at hv; omega),
      fun h => hja (congrArg Fin.val h), fun h => hjb (congrArg Fin.val h), hma, hmb, he_ab, he_aj, he_bj⟩

private lemma triB16_base_ok {m : Nat} (hm : m < 65536) :
    Nat.lor (lk16 T_TRIB_LO (Nat.land m 255)) (lk16 T_TRIB_HI (Nat.shiftRight m 8)) < 65536 ∧
    ∀ j : Fin 16, (Nat.lor (lk16 T_TRIB_LO (Nat.land m 255)) (lk16 T_TRIB_HI (Nat.shiftRight m 8))).testBit j.val = true → TriProp false m j := by
  refine ⟨lor_lt_pow2 (n := 16) (lk16_lt _ _) (lk16_lt _ _), ?_⟩
  intro j hj
  rw [testBit_lor, Bool.or_eq_true] at hj
  rcases hj with h1 | h2
  · have hr := List.all_eq_true.mp (List.all_eq_true.mp checkLkTri_ok _ (List.mem_range.mpr (lo_lt_256 m))) j.val (List.mem_range.mpr j.isLt)
    simp only [Bool.and_eq_true] at hr
    have hl := hr.1.2
    rw [h1] at hl
    simp only [Bool.not_true, Bool.false_or, List.any_eq_true, List.mem_range, Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at hl
    obtain ⟨a, ha_lt, ⟨⟨hma, hja⟩, he_aj⟩, b, hb_lt, ⟨⟨⟨hmb, hab⟩, hjb⟩, he_ab⟩, he_bj⟩ := hl
    rw [lo_testBit_eq m ha_lt] at hma
    rw [lo_testBit_eq m hb_lt] at hmb
    exact ⟨⟨a, by omega⟩, ⟨b, by omega⟩, fun h => hab (congrArg Fin.val h),
      fun h => hja (congrArg Fin.val h), fun h => hjb (congrArg Fin.val h), hma, hmb, he_ab, he_aj, he_bj⟩
  · have hr := List.all_eq_true.mp (List.all_eq_true.mp checkLkTri_ok _ (List.mem_range.mpr (hi_lt_256 hm))) j.val (List.mem_range.mpr j.isLt)
    simp only [Bool.and_eq_true] at hr
    have hl := hr.2
    rw [h2] at hl
    simp only [Bool.not_true, Bool.false_or, List.any_eq_true, List.mem_range, Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at hl
    obtain ⟨a, ha_lt, ⟨⟨hma, hja⟩, he_aj⟩, b, hb_lt, ⟨⟨⟨hmb, hab⟩, hjb⟩, he_ab⟩, he_bj⟩ := hl
    rw [hi_testBit_eq] at hma hmb
    exact ⟨⟨8 + a, by omega⟩, ⟨8 + b, by omega⟩,
      fun h => hab (by have hv := congrArg Fin.val h; dsimp at hv; omega),
      fun h => hja (congrArg Fin.val h), fun h => hjb (congrArg Fin.val h), hma, hmb, he_ab, he_aj, he_bj⟩

private lemma triG16_ok {m : Nat} (hm : m < 65536) :
    triG16 m < 65536 ∧ ∀ j : Fin 16, (triG16 m).testBit j.val = true → TriProp true m j := by
  unfold triG16
  cases Nat.beq (Nat.land m (Nat.sub m 1)) 0 with
  | true => dsimp only; exact ⟨by omega, fun j hj => by simp at hj⟩
  | false =>
    dsimp only
    cases (Nat.beq (Nat.land m 255) 0 || Nat.beq (Nat.shiftRight m 8) 0) with
    | true => exact triG16_base_ok hm
    | false =>
      exact crossStepG_ok (u := 7) (by decide +kernel) (crossStepG_ok (u := 6) (by decide +kernel)
        (crossStepG_ok (u := 5) (by decide +kernel) (crossStepG_ok (u := 4) (by decide +kernel)
        (crossStepG_ok (u := 3) (by decide +kernel) (crossStepG_ok (u := 2) (by decide +kernel)
        (crossStepG_ok (u := 1) (by decide +kernel) (crossStepG_ok (u := 0) (by decide +kernel)
        (triG16_base_ok hm))))))))

private lemma triB16_ok {m : Nat} (hm : m < 65536) :
    triB16 m < 65536 ∧ ∀ j : Fin 16, (triB16 m).testBit j.val = true → TriProp false m j := by
  unfold triB16
  cases Nat.beq (Nat.land m (Nat.sub m 1)) 0 with
  | true => dsimp only; exact ⟨by omega, fun j hj => by simp at hj⟩
  | false =>
    dsimp only
    cases (Nat.beq (Nat.land m 255) 0 || Nat.beq (Nat.shiftRight m 8) 0) with
    | true => exact triB16_base_ok hm
    | false =>
      exact crossStepB_ok (u := 7) (by decide +kernel) (crossStepB_ok (u := 6) (by decide +kernel)
        (crossStepB_ok (u := 5) (by decide +kernel) (crossStepB_ok (u := 4) (by decide +kernel)
        (crossStepB_ok (u := 3) (by decide +kernel) (crossStepB_ok (u := 2) (by decide +kernel)
        (crossStepB_ok (u := 1) (by decide +kernel) (crossStepB_ok (u := 0) (by decide +kernel)
        (triB16_base_ok hm))))))))

private def checkEdge8 (u v shU shV : Nat) : Bool :=
  decide (u < 8) && decide (v < 8) && (u != v) && (shU == u * 16) && (shV == v * 16) && symEdge g8Mask u v

private def checkNonEdge8 (u v shU shV : Nat) : Bool :=
  decide (u < 8) && decide (v < 8) && (u != v) && (shU == u * 16) && (shV == v * 16) && !symEdge g8Mask u v

private def checkInd3_8 (u v w shU shV shW : Nat) : Bool :=
  decide (u < 8) && decide (v < 8) && decide (w < 8) &&
  (u != v) && (u != w) && (v != w) &&
  (shU == u * 16) && (shV == v * 16) && (shW == w * 16) &&
  !symEdge g8Mask u v && !symEdge g8Mask u w && !symEdge g8Mask v w

private lemma clique22_true {r : Fin 8 → Fin 16 → Bool} {u v : Fin 8} {a j : Fin 16}
    (huv : u ≠ v) (haj : a ≠ j)
    (he8 : symEdge g8Mask u.val v.val = true) (he16 : symEdge g16Mask a.val j.val = true)
    (hua : r u a = true) (hva : r v a = true) (huj : r u j = true) (hvj : r v j = true) :
    HasClique r := by
  refine hasClique_of_sym true {u, v} {a, j} (by rw [Finset.card_pair huv, Finset.card_pair haj]; decide) ?_ ?_ ?_
  · intro x hx y hy hxy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact absurd rfl hxy
    · exact he8
    · rw [symEdge_comm _ _ _ (Fin.val_ne_of_ne hxy)]; exact he8
    · exact absurd rfl hxy
  · intro x hx y hy hxy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact absurd rfl hxy
    · exact he16
    · rw [symEdge_comm _ _ _ (Fin.val_ne_of_ne hxy)]; exact he16
    · exact absurd rfl hxy
  · intro x hx y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> assumption

private lemma clique32_false {r : Fin 8 → Fin 16 → Bool} {u v w : Fin 8} {a j : Fin 16}
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) (haj : a ≠ j)
    (he_uv : symEdge g8Mask u.val v.val = false)
    (he_uw : symEdge g8Mask u.val w.val = false)
    (he_vw : symEdge g8Mask v.val w.val = false)
    (he16 : symEdge g16Mask a.val j.val = false)
    (hua : r u a = false) (hva : r v a = false) (hwa : r w a = false)
    (huj : r u j = false) (hvj : r v j = false) (hwj : r w j = false) :
    HasClique r := by
  refine hasClique_of_sym false {u, v, w} {a, j}
    (by rw [card_triple huv huw hvw, Finset.card_pair haj]; decide) ?_ ?_ ?_
  · intro x hx y hy hxy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact absurd rfl hxy
    · exact he_uv
    · exact he_uw
    · rw [symEdge_comm _ _ _ (Fin.val_ne_of_ne hxy)]; exact he_uv
    · exact absurd rfl hxy
    · exact he_vw
    · rw [symEdge_comm _ _ _ (Fin.val_ne_of_ne hxy)]; exact he_uw
    · rw [symEdge_comm _ _ _ (Fin.val_ne_of_ne hxy)]; exact he_vw
    · exact absurd rfl hxy
  · intro x hx y hy hxy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact absurd rfl hxy
    · exact he16
    · rw [symEdge_comm _ _ _ (Fin.val_ne_of_ne hxy)]; exact he16
    · exact absurd rfl hxy
  · intro x hx y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl <;> assumption

private lemma clique13_true {r : Fin 8 → Fin 16 → Bool} (u : Fin 8) {a b j : Fin 16}
    (hab : a ≠ b) (hja : j ≠ a) (hjb : j ≠ b)
    (he_ab : symEdge g16Mask a.val b.val = true)
    (he_aj : symEdge g16Mask a.val j.val = true)
    (he_bj : symEdge g16Mask b.val j.val = true)
    (hua : r u a = true) (hub : r u b = true) (huj : r u j = true) :
    HasClique r := by
  refine hasClique_of_sym true {u} {a, b, j}
    (by rw [Finset.card_singleton, card_triple hab hja.symm hjb.symm]; decide) ?_ ?_ ?_
  · intro x hx y hy hxy
    simp only [Finset.mem_singleton] at hx hy
    subst hx; subst hy; exact absurd rfl hxy
  · intro x hx y hy hxy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact absurd rfl hxy
    · exact he_ab
    · exact he_aj
    · rw [symEdge_comm _ _ _ (Fin.val_ne_of_ne hxy)]; exact he_ab
    · exact absurd rfl hxy
    · exact he_bj
    · rw [symEdge_comm _ _ _ (Fin.val_ne_of_ne hxy)]; exact he_aj
    · rw [symEdge_comm _ _ _ (Fin.val_ne_of_ne hxy)]; exact he_bj
    · exact absurd rfl hxy
  · intro x hx y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    subst hx; rcases hy with rfl | rfl | rfl <;> assumption

private lemma clique23_false {r : Fin 8 → Fin 16 → Bool} {u v : Fin 8} {a b j : Fin 16}
    (huv : u ≠ v) (hab : a ≠ b) (hja : j ≠ a) (hjb : j ≠ b)
    (he8 : symEdge g8Mask u.val v.val = false)
    (he_ab : symEdge g16Mask a.val b.val = false)
    (he_aj : symEdge g16Mask a.val j.val = false)
    (he_bj : symEdge g16Mask b.val j.val = false)
    (hua : r u a = false) (hva : r v a = false)
    (hub : r u b = false) (hvb : r v b = false)
    (huj : r u j = false) (hvj : r v j = false) :
    HasClique r := by
  refine hasClique_of_sym false {u, v} {a, b, j}
    (by rw [Finset.card_pair huv, card_triple hab hja.symm hjb.symm]; decide) ?_ ?_ ?_
  · intro x hx y hy hxy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact absurd rfl hxy
    · exact he8
    · rw [symEdge_comm _ _ _ (Fin.val_ne_of_ne hxy)]; exact he8
    · exact absurd rfl hxy
  · intro x hx y hy hxy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact absurd rfl hxy
    · exact he_ab
    · exact he_aj
    · rw [symEdge_comm _ _ _ (Fin.val_ne_of_ne hxy)]; exact he_ab
    · exact absurd rfl hxy
    · exact he_bj
    · rw [symEdge_comm _ _ _ (Fin.val_ne_of_ne hxy)]; exact he_aj
    · rw [symEdge_comm _ _ _ (Fin.val_ne_of_ne hxy)]; exact he_bj
    · exact absurd rfl hxy
  · intro x hx y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> assumption

private def OptValidB (r : Fin 8 → Fin 16 → Bool) (R : Nat) (o : Option Nat) : Prop :=
  match o with | none => False | some B => ValidRB r R B

private def OptValidR (r : Fin 8 → Fin 16 → Bool) (B : Nat) (o : Option Nat) : Prop :=
  match o with | none => False | some R => ValidRB r R B

private lemma edgeStep_ok {r : Fin 8 → Fin 16 → Bool} (hNo : ¬ HasClique r)
    {u v dr mask shU shV R : Nat} {accB : Option Nat}
    (hc : checkEdge8 u v shU shV = true)
    (hacc : OptValidB r R accB) :
    OptValidB r R (edgeStep dr mask shU shV R accB) := by
  cases accB with
  | none => exact hacc
  | some B =>
    dsimp [OptValidB] at hacc
    unfold checkEdge8 at hc
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq] at hc
    rcases hc with ⟨⟨⟨⟨⟨hu_lt, hv_lt⟩, huv_ne⟩, hshU⟩, hshV⟩, he8⟩
    subst hshU; subst hshV
    let uf : Fin 8 := ⟨u, hu_lt⟩
    let vf : Fin 8 := ⟨v, hv_lt⟩
    have huvf : uf ≠ vf := fun h => huv_ne (congrArg Fin.val h)
    unfold edgeStep
    cases Nat.beq (Nat.land dr mask) 0 with
    | true => exact hacc
    | false =>
      dsimp only
      set ru := getRow R (uf.val * 16)
      set rv := getRow R (vf.val * 16)
      set m := Nat.land ru rv
      have hm_lt : m < 65536 := lt_of_le_of_lt Nat.and_le_left (getRow_lt _ _)
      cases Nat.beq m 0 with
      | true => exact hacc
      | false =>
        dsimp only
        cases hb : Nat.beq (Nat.land m (nbrG16 m)) 0 with
        | false =>
          dsimp [OptValidB]
          have hmn_lt : Nat.land m (nbrG16 m) < 2 ^ 16 := lt_of_le_of_lt Nat.and_le_left hm_lt
          obtain ⟨jv, hjv, htb⟩ := exists_bit_lt hmn_lt hb
          let j : Fin 16 := ⟨jv, hjv⟩
          have htb' : (Nat.land m (nbrG16 m)).testBit j.val = true := htb
          rw [testBit_land, Bool.and_eq_true] at htb'
          obtain ⟨a, hma, haj, he16⟩ := nbrG16_sound hm_lt j htb'.2
          have hmj : m.testBit j.val = true := htb'.1
          dsimp [m, ru, rv] at hma hmj
          simp only [testBit_land, Nat.testBit_and, Bool.and_eq_true, getRow_testBit] at hma hmj
          exact hNo (clique22_true huvf haj he8 he16
            (hacc.2.2.1 uf a hma.1) (hacc.2.2.1 vf a hma.2)
            (hacc.2.2.1 uf j hmj.1) (hacc.2.2.1 vf j hmj.2))
        | true =>
          dsimp [OptValidB]
          have hs1 : Nat.land (nbrG16 m) rv < 65536 := lt_of_le_of_lt Nat.and_le_right (getRow_lt _ _)
          have hs2 : Nat.land (nbrG16 m) ru < 65536 := lt_of_le_of_lt Nat.and_le_right (getRow_lt _ _)
          apply validRB_lor_B hacc (lor_lt_pow2 (shiftRow_lt hs1 uf) (shiftRow_lt hs2 vf))
          intro i j hij
          rw [testBit_lor, Bool.or_eq_true] at hij
          rcases hij with h1 | h2
          · obtain ⟨hi_eq, hjb⟩ := shiftRow_testBit hs1 uf i j h1
            subst hi_eq
            dsimp [ru, rv] at hjb
            simp only [testBit_land, Nat.testBit_and, Bool.and_eq_true, getRow_testBit] at hjb
            obtain ⟨a, hma, haj, he16⟩ := nbrG16_sound hm_lt j hjb.1
            dsimp [m, ru, rv] at hma
            simp only [testBit_land, Nat.testBit_and, Bool.and_eq_true, getRow_testBit] at hma
            cases hr : r uf j
            · rfl
            · exfalso; exact hNo (clique22_true huvf haj he8 he16
                (hacc.2.2.1 uf a hma.1) (hacc.2.2.1 vf a hma.2) hr (hacc.2.2.1 vf j hjb.2))
          · obtain ⟨hi_eq, hjb⟩ := shiftRow_testBit hs2 vf i j h2
            subst hi_eq
            dsimp [ru, rv] at hjb
            simp only [testBit_land, Nat.testBit_and, Bool.and_eq_true, getRow_testBit] at hjb
            obtain ⟨a, hma, haj, he16⟩ := nbrG16_sound hm_lt j hjb.1
            dsimp [m, ru, rv] at hma
            simp only [testBit_land, Nat.testBit_and, Bool.and_eq_true, getRow_testBit] at hma
            cases hr : r vf j
            · rfl
            · exfalso; exact hNo (clique22_true huvf haj he8 he16
                (hacc.2.2.1 uf a hma.1) (hacc.2.2.1 vf a hma.2) (hacc.2.2.1 uf j hjb.2) hr)

private lemma ind3Step_ok {r : Fin 8 → Fin 16 → Bool} (hNo : ¬ HasClique r)
    {u v w db mask shU shV shW B : Nat} {accR : Option Nat}
    (hc : checkInd3_8 u v w shU shV shW = true)
    (hacc : OptValidR r B accR) :
    OptValidR r B (ind3Step db mask shU shV shW B accR) := by
  cases accR with
  | none => exact hacc
  | some R =>
    dsimp [OptValidR] at hacc
    unfold checkInd3_8 at hc
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq, Bool.not_eq_true'] at hc
    rcases hc with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hu_lt, hv_lt⟩, hw_lt⟩, huv⟩, huw⟩, hvw⟩, hshU⟩, hshV⟩, hshW⟩, he_uv⟩, he_uw⟩, he_vw⟩
    subst hshU; subst hshV; subst hshW
    let uf : Fin 8 := ⟨u, hu_lt⟩
    let vf : Fin 8 := ⟨v, hv_lt⟩
    let wf : Fin 8 := ⟨w, hw_lt⟩
    have huvf : uf ≠ vf := fun h => huv (congrArg Fin.val h)
    have huwf : uf ≠ wf := fun h => huw (congrArg Fin.val h)
    have hvwf : vf ≠ wf := fun h => hvw (congrArg Fin.val h)
    unfold ind3Step
    cases Nat.beq (Nat.land db mask) 0 with
    | true => exact hacc
    | false =>
      dsimp only
      set bu := getRow B (uf.val * 16)
      set bv := getRow B (vf.val * 16)
      set bw := getRow B (wf.val * 16)
      set buv := Nat.land bu bv
      set a3 := Nat.land buv bw
      have ha3_lt : a3 < 65536 := lt_of_le_of_lt Nat.and_le_right (getRow_lt _ _)
      cases Nat.beq a3 0 with
      | true => exact hacc
      | false =>
        dsimp only
        cases hb : Nat.beq (Nat.land a3 (nbrB16 a3)) 0 with
        | false =>
          dsimp [OptValidR]
          have hlt : Nat.land a3 (nbrB16 a3) < 2 ^ 16 := lt_of_le_of_lt Nat.and_le_left ha3_lt
          obtain ⟨jv, hjv, htb⟩ := exists_bit_lt hlt hb
          let j : Fin 16 := ⟨jv, hjv⟩
          have htb' : (Nat.land a3 (nbrB16 a3)).testBit j.val = true := htb
          rw [testBit_land, Bool.and_eq_true] at htb'
          obtain ⟨a, ha3a, haj, he16⟩ := nbrB16_sound ha3_lt j htb'.2
          have ha3j : a3.testBit j.val = true := htb'.1
          dsimp [a3, buv, bu, bv, bw] at ha3a ha3j
          simp only [testBit_land, Nat.testBit_and, Bool.and_eq_true, getRow_testBit] at ha3a ha3j
          exact hNo (clique32_false huvf huwf hvwf haj he_uv he_uw he_vw he16
            (hacc.2.2.2 uf a ha3a.1.1) (hacc.2.2.2 vf a ha3a.1.2) (hacc.2.2.2 wf a ha3a.2)
            (hacc.2.2.2 uf j ha3j.1.1) (hacc.2.2.2 vf j ha3j.1.2) (hacc.2.2.2 wf j ha3j.2))
        | true =>
          dsimp [OptValidR]
          have hsU_lt : Nat.land (nbrB16 a3) (Nat.land bv bw) < 65536 :=
            lt_of_le_of_lt Nat.and_le_right (lt_of_le_of_lt Nat.and_le_right (getRow_lt _ _))
          have hsV_lt : Nat.land (nbrB16 a3) (Nat.land bu bw) < 65536 :=
            lt_of_le_of_lt Nat.and_le_right (lt_of_le_of_lt Nat.and_le_right (getRow_lt _ _))
          have hsW_lt : Nat.land (nbrB16 a3) buv < 65536 :=
            lt_of_le_of_lt Nat.and_le_right (lt_of_le_of_lt Nat.and_le_right (getRow_lt _ _))
          apply validRB_lor_R hacc
            (lor_lt_pow2 (shiftRow_lt hsU_lt uf) (lor_lt_pow2 (shiftRow_lt hsV_lt vf) (shiftRow_lt hsW_lt wf)))
          intro i j hij
          rw [testBit_lor, testBit_lor, Bool.or_eq_true, Bool.or_eq_true] at hij
          rcases hij with h1 | h2 | h3
          · obtain ⟨hi_eq, hjb⟩ := shiftRow_testBit hsU_lt uf i j h1
            subst hi_eq
            dsimp [bv, bw] at hjb
            simp only [testBit_land, Nat.testBit_and, Bool.and_eq_true, getRow_testBit] at hjb
            obtain ⟨a, ha3a, haj, he16⟩ := nbrB16_sound ha3_lt j hjb.1
            dsimp [a3, buv, bu, bv, bw] at ha3a
            simp only [testBit_land, Nat.testBit_and, Bool.and_eq_true, getRow_testBit] at ha3a
            cases hr : r uf j
            · exfalso; exact hNo (clique32_false huvf huwf hvwf haj he_uv he_uw he_vw he16
                (hacc.2.2.2 uf a ha3a.1.1) (hacc.2.2.2 vf a ha3a.1.2) (hacc.2.2.2 wf a ha3a.2)
                hr (hacc.2.2.2 vf j hjb.2.1) (hacc.2.2.2 wf j hjb.2.2))
            · rfl
          · obtain ⟨hi_eq, hjb⟩ := shiftRow_testBit hsV_lt vf i j h2
            subst hi_eq
            dsimp [bu, bw] at hjb
            simp only [testBit_land, Nat.testBit_and, Bool.and_eq_true, getRow_testBit] at hjb
            obtain ⟨a, ha3a, haj, he16⟩ := nbrB16_sound ha3_lt j hjb.1
            dsimp [a3, buv, bu, bv, bw] at ha3a
            simp only [testBit_land, Nat.testBit_and, Bool.and_eq_true, getRow_testBit] at ha3a
            cases hr : r vf j
            · exfalso; exact hNo (clique32_false huvf huwf hvwf haj he_uv he_uw he_vw he16
                (hacc.2.2.2 uf a ha3a.1.1) (hacc.2.2.2 vf a ha3a.1.2) (hacc.2.2.2 wf a ha3a.2)
                (hacc.2.2.2 uf j hjb.2.1) hr (hacc.2.2.2 wf j hjb.2.2))
            · rfl
          · obtain ⟨hi_eq, hjb⟩ := shiftRow_testBit hsW_lt wf i j h3
            subst hi_eq
            dsimp [buv, bu, bv] at hjb
            simp only [testBit_land, Nat.testBit_and, Bool.and_eq_true, getRow_testBit] at hjb
            obtain ⟨a, ha3a, haj, he16⟩ := nbrB16_sound ha3_lt j hjb.1
            dsimp [a3, buv, bu, bv, bw] at ha3a
            simp only [testBit_land, Nat.testBit_and, Bool.and_eq_true, getRow_testBit] at ha3a
            cases hr : r wf j
            · exfalso; exact hNo (clique32_false huvf huwf hvwf haj he_uv he_uw he_vw he16
                (hacc.2.2.2 uf a ha3a.1.1) (hacc.2.2.2 vf a ha3a.1.2) (hacc.2.2.2 wf a ha3a.2)
                (hacc.2.2.2 uf j hjb.2.1) (hacc.2.2.2 vf j hjb.2.2) hr)
            · rfl

private lemma triGStep_ok {r : Fin 8 → Fin 16 → Bool} (hNo : ¬ HasClique r)
    (u : Fin 8) {dr bit sh R B : Nat} (hsh : sh = u.val * 16)
    (hacc : ValidRB r R B) :
    ValidRB r R (triGStep dr bit sh R B) := by
  subst hsh
  unfold triGStep
  cases Nat.beq (Nat.land dr bit) 0 with
  | true => exact hacc
  | false =>
    dsimp only
    obtain ⟨ht_lt, ht_ok⟩ := triG16_ok (getRow_lt R (u.val * 16))
    apply validRB_lor_B hacc (shiftRow_lt ht_lt u)
    intro i j hij
    obtain ⟨hi_eq, hjb⟩ := shiftRow_testBit ht_lt u i j hij
    subst hi_eq
    obtain ⟨a, b, hab, hja, hjb_ne, ha, hb, e1, e2, e3⟩ := ht_ok j hjb
    rw [getRow_testBit] at ha hb
    cases hr : r i j
    · rfl
    · exfalso; exact hNo (clique13_true i hab hja hjb_ne e1 e2 e3
        (hacc.2.2.1 i a ha) (hacc.2.2.1 i b hb) hr)

private lemma nonEdgeStep_ok {r : Fin 8 → Fin 16 → Bool} (hNo : ¬ HasClique r)
    {u v db mask shU shV B0 R B : Nat}
    (hc : checkNonEdge8 u v shU shV = true)
    (hb0 : ValidRB r R B0)
    (hacc : ValidRB r R B) :
    ValidRB r (nonEdgeStep db mask shU shV B0 R) B := by
  unfold checkNonEdge8 at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq, Bool.not_eq_true'] at hc
  rcases hc with ⟨⟨⟨⟨⟨hu_lt, hv_lt⟩, huv⟩, hshU⟩, hshV⟩, he8⟩
  subst hshU; subst hshV
  let uf : Fin 8 := ⟨u, hu_lt⟩
  let vf : Fin 8 := ⟨v, hv_lt⟩
  have huvf : uf ≠ vf := fun h => huv (congrArg Fin.val h)
  unfold nonEdgeStep
  cases Nat.beq (Nat.land db mask) 0 with
  | true => exact hacc
  | false =>
    dsimp only
    set bu := getRow B0 (uf.val * 16)
    set bv := getRow B0 (vf.val * 16)
    set m := Nat.land bu bv
    have hm_lt : m < 65536 := lt_of_le_of_lt Nat.and_le_left (getRow_lt _ _)
    cases Nat.beq (Nat.land m (Nat.sub m 1)) 0 with
    | true => exact hacc
    | false =>
      dsimp only
      obtain ⟨ht_lt, ht_ok⟩ := triB16_ok hm_lt
      have hs1 : Nat.land (triB16 m) bv < 65536 := lt_of_le_of_lt Nat.and_le_left ht_lt
      have hs2 : Nat.land (triB16 m) bu < 65536 := lt_of_le_of_lt Nat.and_le_left ht_lt
      apply validRB_lor_R hacc (lor_lt_pow2 (shiftRow_lt hs1 uf) (shiftRow_lt hs2 vf))
      intro i j hij
      rw [testBit_lor, Bool.or_eq_true] at hij
      rcases hij with h1 | h2
      · obtain ⟨hi_eq, hjb⟩ := shiftRow_testBit hs1 uf i j h1
        subst hi_eq
        dsimp [bv] at hjb
        simp only [testBit_land, Nat.testBit_and, Bool.and_eq_true, getRow_testBit] at hjb
        obtain ⟨a, b, hab, hja, hjb_ne, ha, hb, e1, e2, e3⟩ := ht_ok j hjb.1
        dsimp [m, bu, bv] at ha hb
        simp only [testBit_land, Nat.testBit_and, Bool.and_eq_true, getRow_testBit] at ha hb
        cases hr : r uf j
        · exfalso; exact hNo (clique23_false huvf hab hja hjb_ne he8 e1 e2 e3
            (hb0.2.2.2 uf a ha.1) (hb0.2.2.2 vf a ha.2)
            (hb0.2.2.2 uf b hb.1) (hb0.2.2.2 vf b hb.2)
            hr (hb0.2.2.2 vf j hjb.2))
        · rfl
      · obtain ⟨hi_eq, hjb⟩ := shiftRow_testBit hs2 vf i j h2
        subst hi_eq
        dsimp [bu] at hjb
        simp only [testBit_land, Nat.testBit_and, Bool.and_eq_true, getRow_testBit] at hjb
        obtain ⟨a, b, hab, hja, hjb_ne, ha, hb, e1, e2, e3⟩ := ht_ok j hjb.1
        dsimp [m, bu, bv] at ha hb
        simp only [testBit_land, Nat.testBit_and, Bool.and_eq_true, getRow_testBit] at ha hb
        cases hr : r vf j
        · exfalso; exact hNo (clique23_false huvf hab hja hjb_ne he8 e1 e2 e3
            (hb0.2.2.2 uf a ha.1) (hb0.2.2.2 vf a ha.2)
            (hb0.2.2.2 uf b hb.1) (hb0.2.2.2 vf b hb.2)
            (hb0.2.2.2 uf j hjb.2) hr)
        · rfl

private def lexCol : List (Nat × Nat) → (Nat → Nat → Bool) → Nat
  | [], _ => 0
  | (i, j) :: t, f => (if f i j then 2 ^ t.length else 0) + lexCol t f

private def col0List : List (Nat × Nat) := (List.range 8).map fun i => (i, 0)

private def colWord (c : Fin 8 → Bool) : Nat :=
  lexCol col0List (fun i _ => c (Fin.ofNat 8 i))

private lemma packedColWord : ∀ (b0 b1 b2 b3 b4 b5 b6 b7 : Bool),
    colWord ![b0, b1, b2, b3, b4, b5, b6, b7] < 256 ∧
    ∀ i : Fin 8, (![b0, b1, b2, b3, b4, b5, b6, b7] : Fin 8 → Bool) i =
      (colWord ![b0, b1, b2, b3, b4, b5, b6, b7]).testBit (7 - i.val) := by
  decide +kernel

private lemma colWord_lt (c : Fin 8 → Bool) : colWord c < 256 := by
  have heq : (![c 0, c 1, c 2, c 3, c 4, c 5, c 6, c 7] : Fin 8 → Bool) = c := by
    funext i; fin_cases i <;> rfl
  simpa only [heq] using (packedColWord (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) (c 6) (c 7)).1

private lemma colWord_testBit (c : Fin 8 → Bool) (i : Fin 8) :
    (colWord c).testBit (7 - i.val) = c i := by
  have heq : (![c 0, c 1, c 2, c 3, c 4, c 5, c 6, c 7] : Fin 8 → Bool) = c := by
    funext k; fin_cases k <;> rfl
  simpa only [heq] using ((packedColWord (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) (c 6) (c 7)).2 i).symm

private def checkScatGather : Bool :=
  (List.range 256).all fun w =>
    decide (scatterBase w < 2 ^ 113) &&
    ((Nat.land (Nat.shiftRight (Nat.mul (scatterBase w) M_GATHER) 112) 255) == w) &&
    (List.range 113).all fun p =>
      (scatterBase w).testBit p == (COL0_MASK.testBit p && w.testBit (7 - p / 16))

private theorem checkScatGather_ok : checkScatGather = true := by decide +kernel

private def checkCol0Mask : Bool :=
  decide (COL0_MASK < 2 ^ 113) &&
  (List.range 113).all fun p =>
    !COL0_MASK.testBit p || ((p == (p / 16) * 16) && decide (p / 16 < 8))

private theorem checkCol0Mask_ok : checkCol0Mask = true := by decide +kernel

private lemma scatGather_props {w : Nat} (hw : w < 256) :
    scatterBase w < 2 ^ 113 ∧
    Nat.land (Nat.shiftRight (Nat.mul (scatterBase w) M_GATHER) 112) 255 = w ∧
    ∀ p, p < 113 → (scatterBase w).testBit p = (COL0_MASK.testBit p && w.testBit (7 - p / 16)) := by
  have h := List.all_eq_true.mp checkScatGather_ok w (List.mem_range.mpr hw)
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  refine ⟨h.1.1, h.1.2, fun p hp => ?_⟩
  have hp2 := List.all_eq_true.mp h.2 p (List.mem_range.mpr hp)
  exact beq_iff_eq.mp hp2

private lemma gatherCol_eq_colWord (X j : Nat) :
    gatherCol X j = colWord (fun i => X.testBit (i.val * 16 + j)) := by
  set w := colWord (fun i => X.testBit (i.val * 16 + j))
  obtain ⟨hs_lt, hmul, hs_tb⟩ := scatGather_props (colWord_lt _)
  have hcm := checkCol0Mask_ok
  unfold checkCol0Mask at hcm
  rw [Bool.and_eq_true, decide_eq_true_eq] at hcm
  suffices heq : Nat.land (Nat.shiftRight X j) COL0_MASK = scatterBase w by
    unfold gatherCol; rw [heq]; exact hmul
  apply Nat.eq_of_testBit_eq
  intro p
  by_cases hp : p < 113
  · rw [hs_tb p hp, testBit_land]
    have hsh_eq : (Nat.shiftRight X j).testBit p = X.testBit (j + p) := by
      change (X >>> j).testBit p = X.testBit (j + p)
      exact Nat.testBit_shiftRight X
    rw [hsh_eq]
    cases hcp : COL0_MASK.testBit p
    · simp
    · simp only [Bool.true_and, Bool.and_true]
      have hp_prop := List.all_eq_true.mp hcm.2 p (List.mem_range.mpr hp)
      rw [hcp] at hp_prop
      simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hp_prop
      have hwb := colWord_testBit (fun i => X.testBit (i.val * 16 + j)) ⟨p / 16, hp_prop.2⟩
      dsimp only at hwb
      rw [hwb, ← hp_prop.1, Nat.add_comm]
  · have h1 : (Nat.land (Nat.shiftRight X j) COL0_MASK).testBit p = false :=
      Nat.testBit_lt_two_pow (lt_of_le_of_lt Nat.and_le_right
        (lt_of_lt_of_le hcm.1 (pow2_mono (by omega))))
    have h2 : (scatterBase w).testBit p = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hs_lt (pow2_mono (by omega)))
    rw [h1, h2]

private lemma gatherCol_testBit (X j : Nat) (i : Fin 8) :
    (gatherCol X j).testBit (7 - i.val) = X.testBit (i.val * 16 + j) := by
  rw [gatherCol_eq_colWord, colWord_testBit]

private lemma scatterCol_lt {w j : Nat} (hw : w < 256) (hj : j < 15) :
    scatterCol w j < 2 ^ 128 := by
  unfold scatterCol
  change (scatterBase w) <<< j < 2 ^ 128
  rw [Nat.shiftLeft_eq]
  have hs := (scatGather_props hw).1
  calc scatterBase w * 2 ^ j
      < 2 ^ 113 * 2 ^ j := Nat.mul_lt_mul_of_pos_right hs (by positivity)
    _ = 2 ^ (113 + j) := (pow_add 2 113 j).symm
    _ ≤ 2 ^ 128 := pow2_mono (by omega)

private lemma scatterCol_testBit {w j : Nat} (hw : w < 256) (hj : j < 16)
    (i : Fin 8) (j0 : Fin 16)
    (h : (scatterCol w j).testBit (i.val * 16 + j0.val) = true) :
    j0.val = j ∧ w.testBit (7 - i.val) = true := by
  unfold scatterCol at h
  change ((scatterBase w) <<< j).testBit (i.val * 16 + j0.val) = true at h
  rw [Nat.shiftLeft_eq, Nat.testBit_mul_two_pow] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hs_lt, _, hs_tb⟩ := scatGather_props hw
  set p := i.val * 16 + j0.val - j
  have hp_lt : p < 113 := by
    by_contra hge
    have hf := Nat.testBit_lt_two_pow (lt_of_lt_of_le hs_lt (pow2_mono (by omega))) (i := p)
    rw [h.2] at hf; cases hf
  rw [hs_tb p hp_lt, Bool.and_eq_true] at h
  have hcm := checkCol0Mask_ok
  unfold checkCol0Mask at hcm
  rw [Bool.and_eq_true, decide_eq_true_eq] at hcm
  have hp_prop := List.all_eq_true.mp hcm.2 p (List.mem_range.mpr hp_lt)
  rw [h.2.1] at hp_prop
  simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hp_prop
  have hj_eq : j0.val = j := by have := j0.isLt; omega
  have hi_eq : p / 16 = i.val := by omega
  rw [hi_eq] at h
  exact ⟨hj_eq, h.2.2⟩

private def checkNib256 : Bool :=
  (List.range 256).all fun rc =>
    (List.range 256).all fun w =>
      (((nib256 TF_R_LO (Nat.land rc 15)).testBit w && (nib256 TF_R_HI (Nat.shiftRight rc 4)).testBit w) ==
        ((Nat.land w rc) == rc)) &&
      (((nib256 TF_B_LO (Nat.land rc 15)).testBit w && (nib256 TF_B_HI (Nat.shiftRight rc 4)).testBit w) ==
        ((Nat.land w rc) == 0))

private theorem checkNib256_ok : checkNib256 = true := by decide +kernel

private lemma nib_filter_mem {rc bc w : Nat} (hw : w < 256) (hrc_lt : rc < 256) (hbc_lt : bc < 256)
    (hrc : ∀ k < 8, rc.testBit k = true → w.testBit k = true)
    (hbc : ∀ k < 8, bc.testBit k = true → w.testBit k = false) :
    (Nat.land
      (Nat.land (nib256 TF_R_LO (Nat.land rc 15)) (nib256 TF_R_HI (Nat.shiftRight rc 4)))
      (Nat.land (nib256 TF_B_LO (Nat.land bc 15)) (nib256 TF_B_HI (Nat.shiftRight bc 4)))).testBit w = true := by
  have hm := checkNib256_ok
  have h2 := List.all_eq_true.mp (List.all_eq_true.mp hm rc (List.mem_range.mpr hrc_lt)) w (List.mem_range.mpr hw)
  have hb2 := List.all_eq_true.mp (List.all_eq_true.mp hm bc (List.mem_range.mpr hbc_lt)) w (List.mem_range.mpr hw)
  simp only [Bool.and_eq_true, beq_iff_eq] at h2 hb2
  have hrc8 : rc < 2 ^ 8 := hrc_lt
  have hbc8 : bc < 2 ^ 8 := hbc_lt
  have hw_rc : Nat.land w rc = rc := by
    apply Nat.eq_of_testBit_eq; intro k
    rw [testBit_land]
    by_cases hk : k < 8
    · cases hrk : rc.testBit k
      · simp
      · simp [hrc k hk hrk]
    · have hf : rc.testBit k = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hrc8 (pow2_mono (by omega)))
      simp [hf]
  have hw_bc : Nat.land w bc = 0 := by
    apply Nat.eq_of_testBit_eq; intro k
    rw [testBit_land, Nat.zero_testBit]
    by_cases hk : k < 8
    · cases hbk : bc.testBit k
      · simp
      · simp [hbc k hk hbk]
    · have hf : bc.testBit k = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hbc8 (pow2_mono (by omega)))
      simp [hf]
  have hr_ok : ((nib256 TF_R_LO (Nat.land rc 15)).testBit w && (nib256 TF_R_HI (Nat.shiftRight rc 4)).testBit w) = true := by
    rw [h2.1]; exact beq_iff_eq.mpr hw_rc
  have hb_ok : ((nib256 TF_B_LO (Nat.land bc 15)).testBit w && (nib256 TF_B_HI (Nat.shiftRight bc 4)).testBit w) = true := by
    rw [hb2.2]; exact beq_iff_eq.mpr hw_bc
  rw [Bool.and_eq_true] at hr_ok hb_ok
  simp only [testBit_land, hr_ok.1, hr_ok.2, hb_ok.1, hb_ok.2, Bool.and_self]

private lemma mustBit_lt {v mask bit : Nat} (hb : bit < 256) : mustBit v mask bit < 256 := by
  unfold mustBit; cases Nat.beq (Nat.land v mask) 0 <;> dsimp only <;> omega

private lemma mustBit_hit {v mask b p w : Nat} (hvw : v.testBit w = true)
    (hm : (mustBit v mask (1 <<< b)).testBit p = true) :
    p = b ∧ mask.testBit w = false := by
  unfold mustBit at hm
  cases hb : Nat.beq (Nat.land v mask) 0 with
  | false => rw [hb] at hm; simp at hm
  | true =>
    rw [hb] at hm; dsimp only at hm
    rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, decide_eq_true_eq] at hm
    have hz : (Nat.land v mask).testBit w = false := by
      rw [Nat.eq_of_beq_eq_true hb]; simp
    rw [testBit_land, hvw, Bool.true_and] at hz
    exact ⟨hm.symm, hz⟩

private def checkMustMasks : Bool :=
  (List.range 256).all fun w =>
    (M0_0.testBit w == !w.testBit 7) && (M1_0.testBit w == w.testBit 7) &&
    (M0_1.testBit w == !w.testBit 6) && (M1_1.testBit w == w.testBit 6) &&
    (M0_2.testBit w == !w.testBit 5) && (M1_2.testBit w == w.testBit 5) &&
    (M0_3.testBit w == !w.testBit 4) && (M1_3.testBit w == w.testBit 4) &&
    (M0_4.testBit w == !w.testBit 3) && (M1_4.testBit w == w.testBit 3) &&
    (M0_5.testBit w == !w.testBit 2) && (M1_5.testBit w == w.testBit 2) &&
    (M0_6.testBit w == !w.testBit 1) && (M1_6.testBit w == w.testBit 1) &&
    (M0_7.testBit w == !w.testBit 0) && (M1_7.testBit w == w.testBit 0)

private theorem checkMustMasks_ok : checkMustMasks = true := by decide +kernel

private def OptValidPair (r : Fin 8 → Fin 16 → Bool) (o : Option (Nat × Nat)) : Prop :=
  match o with | none => False | some (R, B) => ValidRB r R B

private lemma gatherCol_lt (X j : Nat) : gatherCol X j < 256 :=
  land_lt_pow2 _ (n := 8) (by decide)

private lemma gacStep_ok {r : Fin 8 → Fin 16 → Bool}
    {dc valid : Nat} (jf : Fin 16) (hj_lt : jf.val < 15)
    {R_mid B_mid : Nat} {acc : Option (Nat × Nat)}
    (hmid : ValidRB r R_mid B_mid)
    (hval : valid.testBit (colWord (fun i => r i jf)) = true)
    (hacc : OptValidPair r acc) :
    OptValidPair r (gacStep dc valid jf.val R_mid B_mid acc) := by
  cases acc with
  | none => exact hacc
  | some p =>
    rcases p with ⟨R, B⟩
    dsimp [OptValidPair] at hacc
    unfold gacStep
    cases Nat.beq (Nat.land dc (Nat.shiftLeft 1 jf.val)) 0 with
    | true => exact hacc
    | false =>
      dsimp only
      set rc := gatherCol R_mid jf.val
      set bc := gatherCol B_mid jf.val
      set w := colWord (fun i => r i jf)
      have hw_lt : w < 256 := colWord_lt _
      have hrc_w : ∀ k < 8, rc.testBit k = true → w.testBit k = true := by
        intro k hk hrk
        let i : Fin 8 := ⟨7 - k, by omega⟩
        have hk_eq : k = 7 - i.val := by dsimp [i]; omega
        rw [hk_eq] at hrk ⊢
        rw [gatherCol_testBit] at hrk
        rw [colWord_testBit]
        exact hmid.2.2.1 i jf hrk
      have hbc_w : ∀ k < 8, bc.testBit k = true → w.testBit k = false := by
        intro k hk hbk
        let i : Fin 8 := ⟨7 - k, by omega⟩
        have hk_eq : k = 7 - i.val := by dsimp [i]; omega
        rw [hk_eq] at hbk ⊢
        rw [gatherCol_testBit] at hbk
        rw [colWord_testBit]
        exact hmid.2.2.2 i jf hbk
      have hnib : (Nat.land
          (Nat.land (nib256 TF_R_LO (Nat.land rc 15)) (nib256 TF_R_HI (Nat.shiftRight rc 4)))
          (Nat.land (nib256 TF_B_LO (Nat.land bc 15)) (nib256 TF_B_HI (Nat.shiftRight bc 4)))).testBit w = true :=
        nib_filter_mem hw_lt (gatherCol_lt _ _) (gatherCol_lt _ _) hrc_w hbc_w
      set v := Nat.land valid
        (Nat.land
          (Nat.land (nib256 TF_R_LO (Nat.land rc 15)) (nib256 TF_R_HI (Nat.shiftRight rc 4)))
          (Nat.land (nib256 TF_B_LO (Nat.land bc 15)) (nib256 TF_B_HI (Nat.shiftRight bc 4))))
      have hvw : v.testBit w = true := by
        simp only [v, testBit_land, Nat.testBit_and, Bool.and_eq_true]
        simp only [testBit_land, Nat.testBit_and, Bool.and_eq_true] at hnib
        exact ⟨hval, hnib⟩
      cases hvb : Nat.beq v 0 with
      | true =>
        dsimp [OptValidPair]
        have hvz : v = 0 := Nat.eq_of_beq_eq_true hvb
        rw [hvz, Nat.zero_testBit] at hvw; cases hvw
      | false =>
        dsimp [OptValidPair]
        have hmw := List.all_eq_true.mp checkMustMasks_ok w (List.mem_range.mpr hw_lt)
        simp only [Bool.and_eq_true, beq_iff_eq] at hmw
        rcases hmw with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨m00, m10⟩, m01⟩, m11⟩, m02⟩, m12⟩, m03⟩, m13⟩, m04⟩, m14⟩, m05⟩, m15⟩, m06⟩, m16⟩, m07⟩, m17⟩
        set nr := Nat.lor (Nat.lor (Nat.lor (mustBit v M0_0 128) (mustBit v M0_1 64)) (Nat.lor (mustBit v M0_2 32) (mustBit v M0_3 16))) (Nat.lor (Nat.lor (mustBit v M0_4 8) (mustBit v M0_5 4)) (Nat.lor (mustBit v M0_6 2) (mustBit v M0_7 1)))
        set nb := Nat.lor (Nat.lor (Nat.lor (mustBit v M1_0 128) (mustBit v M1_1 64)) (Nat.lor (mustBit v M1_2 32) (mustBit v M1_3 16))) (Nat.lor (Nat.lor (mustBit v M1_4 8) (mustBit v M1_5 4)) (Nat.lor (mustBit v M1_6 2) (mustBit v M1_7 1)))
        have hnr_lt : nr < 256 :=
          lor_lt_pow2 (n := 8)
            (lor_lt_pow2 (n := 8) (lor_lt_pow2 (n := 8) (mustBit_lt (by decide)) (mustBit_lt (by decide)))
                                  (lor_lt_pow2 (n := 8) (mustBit_lt (by decide)) (mustBit_lt (by decide))))
            (lor_lt_pow2 (n := 8) (lor_lt_pow2 (n := 8) (mustBit_lt (by decide)) (mustBit_lt (by decide)))
                                  (lor_lt_pow2 (n := 8) (mustBit_lt (by decide)) (mustBit_lt (by decide))))
        have hnb_lt : nb < 256 :=
          lor_lt_pow2 (n := 8)
            (lor_lt_pow2 (n := 8) (lor_lt_pow2 (n := 8) (mustBit_lt (by decide)) (mustBit_lt (by decide)))
                                  (lor_lt_pow2 (n := 8) (mustBit_lt (by decide)) (mustBit_lt (by decide))))
            (lor_lt_pow2 (n := 8) (lor_lt_pow2 (n := 8) (mustBit_lt (by decide)) (mustBit_lt (by decide)))
                                  (lor_lt_pow2 (n := 8) (mustBit_lt (by decide)) (mustBit_lt (by decide))))
        have h1 : ValidRB r (Nat.lor R (scatterCol nr jf.val)) B := by
          apply validRB_lor_R hacc (scatterCol_lt hnr_lt hj_lt)
          intro i j0 hij
          obtain ⟨hj_eq, htb⟩ := scatterCol_testBit hnr_lt jf.isLt i j0 hij
          have hjf : j0 = jf := Fin.ext hj_eq
          subst hjf
          rw [← colWord_testBit (fun k => r k j0) i]
          simp only [nr, testBit_lor, Nat.testBit_or, Bool.or_eq_true] at htb
          rcases htb with (((h | h) | (h | h)) | ((h | h) | (h | h)))
          · obtain ⟨hp, hm0⟩ := mustBit_hit (b := 7) hvw h; rw [hp]; rw [m00, Bool.not_eq_false'] at hm0; exact hm0
          · obtain ⟨hp, hm0⟩ := mustBit_hit (b := 6) hvw h; rw [hp]; rw [m01, Bool.not_eq_false'] at hm0; exact hm0
          · obtain ⟨hp, hm0⟩ := mustBit_hit (b := 5) hvw h; rw [hp]; rw [m02, Bool.not_eq_false'] at hm0; exact hm0
          · obtain ⟨hp, hm0⟩ := mustBit_hit (b := 4) hvw h; rw [hp]; rw [m03, Bool.not_eq_false'] at hm0; exact hm0
          · obtain ⟨hp, hm0⟩ := mustBit_hit (b := 3) hvw h; rw [hp]; rw [m04, Bool.not_eq_false'] at hm0; exact hm0
          · obtain ⟨hp, hm0⟩ := mustBit_hit (b := 2) hvw h; rw [hp]; rw [m05, Bool.not_eq_false'] at hm0; exact hm0
          · obtain ⟨hp, hm0⟩ := mustBit_hit (b := 1) hvw h; rw [hp]; rw [m06, Bool.not_eq_false'] at hm0; exact hm0
          · obtain ⟨hp, hm0⟩ := mustBit_hit (b := 0) hvw h; rw [hp]; rw [m07, Bool.not_eq_false'] at hm0; exact hm0
        apply validRB_lor_B h1 (scatterCol_lt hnb_lt hj_lt)
        intro i j0 hij
        obtain ⟨hj_eq, htb⟩ := scatterCol_testBit hnb_lt jf.isLt i j0 hij
        have hjf : j0 = jf := Fin.ext hj_eq
        subst hjf
        rw [← colWord_testBit (fun k => r k j0) i]
        simp only [nb, testBit_lor, Nat.testBit_or, Bool.or_eq_true] at htb
        rcases htb with (((h | h) | (h | h)) | ((h | h) | (h | h)))
        · obtain ⟨hp, hm1⟩ := mustBit_hit (b := 7) hvw h; rw [hp]; rwa [m10] at hm1
        · obtain ⟨hp, hm1⟩ := mustBit_hit (b := 6) hvw h; rw [hp]; rwa [m11] at hm1
        · obtain ⟨hp, hm1⟩ := mustBit_hit (b := 5) hvw h; rw [hp]; rwa [m12] at hm1
        · obtain ⟨hp, hm1⟩ := mustBit_hit (b := 4) hvw h; rw [hp]; rwa [m13] at hm1
        · obtain ⟨hp, hm1⟩ := mustBit_hit (b := 3) hvw h; rw [hp]; rwa [m14] at hm1
        · obtain ⟨hp, hm1⟩ := mustBit_hit (b := 2) hvw h; rw [hp]; rwa [m15] at hm1
        · obtain ⟨hp, hm1⟩ := mustBit_hit (b := 1) hvw h; rw [hp]; rwa [m16] at hm1
        · obtain ⟨hp, hm1⟩ := mustBit_hit (b := 0) hvw h; rw [hp]; rwa [m17] at hm1

private def OptValid5 (r : Fin 8 → Fin 16 → Bool) (o : Option (Nat × Nat × Nat × Nat × Nat)) : Prop :=
  match o with | none => False | some (_, _, _, R, B) => ValidRB r R B

private lemma sweepPacked_ok {r : Fin 8 → Fin 16 → Bool} (hNo : ¬ HasClique r)
    {v1 vj dr db dc R0 B0 : Nat}
    (hv1 : v1.testBit (colWord (fun i => r i 1)) = true)
    (hvj : ∀ j : Fin 16, 2 ≤ j.val → j.val ≤ 7 → vj.testBit (colWord (fun i => r i j)) = true)
    (hv0 : ValidRB r R0 B0) :
    OptValid5 r (sweepPacked v1 vj dr db dc R0 B0) := by
  unfold sweepPacked
  have hB1 : OptValidB r R0 (edgeStep dr 144 64 112 R0 (edgeStep dr 136 48 112 R0 (edgeStep dr 72 48 96 R0 (edgeStep dr 132 32 112 R0 (edgeStep dr 68 32 96 R0 (edgeStep dr 36 32 80 R0 (edgeStep dr 66 16 96 R0 (edgeStep dr 34 16 80 R0 (edgeStep dr 18 16 64 R0 (edgeStep dr 33 0 80 R0 (edgeStep dr 17 0 64 R0 (edgeStep dr 9 0 48 R0 (some B0))))))))))))) := edgeStep_ok hNo (u := 4) (v := 7) (by decide +kernel) (edgeStep_ok hNo (u := 3) (v := 7) (by decide +kernel) (edgeStep_ok hNo (u := 3) (v := 6) (by decide +kernel) (edgeStep_ok hNo (u := 2) (v := 7) (by decide +kernel) (edgeStep_ok hNo (u := 2) (v := 6) (by decide +kernel) (edgeStep_ok hNo (u := 2) (v := 5) (by decide +kernel) (edgeStep_ok hNo (u := 1) (v := 6) (by decide +kernel) (edgeStep_ok hNo (u := 1) (v := 5) (by decide +kernel) (edgeStep_ok hNo (u := 1) (v := 4) (by decide +kernel) (edgeStep_ok hNo (u := 0) (v := 5) (by decide +kernel) (edgeStep_ok hNo (u := 0) (v := 4) (by decide +kernel) (edgeStep_ok hNo (u := 0) (v := 3) (by decide +kernel) (hv0))))))))))))
  cases hB1_eq : (edgeStep dr 144 64 112 R0 (edgeStep dr 136 48 112 R0 (edgeStep dr 72 48 96 R0 (edgeStep dr 132 32 112 R0 (edgeStep dr 68 32 96 R0 (edgeStep dr 36 32 80 R0 (edgeStep dr 66 16 96 R0 (edgeStep dr 34 16 80 R0 (edgeStep dr 18 16 64 R0 (edgeStep dr 33 0 80 R0 (edgeStep dr 17 0 64 R0 (edgeStep dr 9 0 48 R0 (some B0))))))))))))) with
  | none => rw [hB1_eq] at hB1; exact hB1
  | some B1 =>
    rw [hB1_eq] at hB1; dsimp [OptValidB] at hB1; dsimp only
    have hR1 : OptValidR r B0 (ind3Step db 224 80 96 112 B0 (ind3Step db 112 64 80 96 B0 (ind3Step db 56 48 64 80 B0 (ind3Step db 28 32 48 64 B0 (ind3Step db 14 16 32 48 B0 (ind3Step db 193 0 96 112 B0 (ind3Step db 131 0 16 112 B0 (ind3Step db 7 0 16 32 B0 (some R0))))))))) := ind3Step_ok hNo (u := 5) (v := 6) (w := 7) (by decide +kernel) (ind3Step_ok hNo (u := 4) (v := 5) (w := 6) (by decide +kernel) (ind3Step_ok hNo (u := 3) (v := 4) (w := 5) (by decide +kernel) (ind3Step_ok hNo (u := 2) (v := 3) (w := 4) (by decide +kernel) (ind3Step_ok hNo (u := 1) (v := 2) (w := 3) (by decide +kernel) (ind3Step_ok hNo (u := 0) (v := 6) (w := 7) (by decide +kernel) (ind3Step_ok hNo (u := 0) (v := 1) (w := 7) (by decide +kernel) (ind3Step_ok hNo (u := 0) (v := 1) (w := 2) (by decide +kernel) (hv0))))))))
    cases hR1_eq : (ind3Step db 224 80 96 112 B0 (ind3Step db 112 64 80 96 B0 (ind3Step db 56 48 64 80 B0 (ind3Step db 28 32 48 64 B0 (ind3Step db 14 16 32 48 B0 (ind3Step db 193 0 96 112 B0 (ind3Step db 131 0 16 112 B0 (ind3Step db 7 0 16 32 B0 (some R0))))))))) with
    | none => rw [hR1_eq] at hR1; exact hR1
    | some R1 =>
      rw [hR1_eq] at hR1; dsimp [OptValidR] at hR1; dsimp only
      have hB2 : ValidRB r R0 (triGStep dr 128 112 R0 (triGStep dr 64 96 R0 (triGStep dr 32 80 R0 (triGStep dr 16 64 R0 (triGStep dr 8 48 R0 (triGStep dr 4 32 R0 (triGStep dr 2 16 R0 (triGStep dr 1 0 R0 (B1))))))))) := triGStep_ok hNo 7 rfl (triGStep_ok hNo 6 rfl (triGStep_ok hNo 5 rfl (triGStep_ok hNo 4 rfl (triGStep_ok hNo 3 rfl (triGStep_ok hNo 2 rfl (triGStep_ok hNo 1 rfl (triGStep_ok hNo 0 rfl (hB1))))))))
      have hMid0 : ValidRB r R1 (triGStep dr 128 112 R0 (triGStep dr 64 96 R0 (triGStep dr 32 80 R0 (triGStep dr 16 64 R0 (triGStep dr 8 48 R0 (triGStep dr 4 32 R0 (triGStep dr 2 16 R0 (triGStep dr 1 0 R0 (B1))))))))) := ⟨hR1.1, hB2.2.1, hR1.2.2.1, hB2.2.2.2⟩
      have hB0_R1 : ValidRB r R1 B0 := ⟨hR1.1, hv0.2.1, hR1.2.2.1, hv0.2.2.2⟩
      have hNE0 : ValidRB r (nonEdgeStep db 3 0 16 B0 (R1)) (triGStep dr 128 112 R0 (triGStep dr 64 96 R0 (triGStep dr 32 80 R0 (triGStep dr 16 64 R0 (triGStep dr 8 48 R0 (triGStep dr 4 32 R0 (triGStep dr 2 16 R0 (triGStep dr 1 0 R0 (B1))))))))) :=
        nonEdgeStep_ok hNo (u := 0) (v := 1) (by decide +kernel) (⟨(hMid0).1, hv0.2.1, (hMid0).2.2.1, hv0.2.2.2⟩) hMid0
      have hNE1 : ValidRB r (nonEdgeStep db 5 0 32 B0 (nonEdgeStep db 3 0 16 B0 (R1))) (triGStep dr 128 112 R0 (triGStep dr 64 96 R0 (triGStep dr 32 80 R0 (triGStep dr 16 64 R0 (triGStep dr 8 48 R0 (triGStep dr 4 32 R0 (triGStep dr 2 16 R0 (triGStep dr 1 0 R0 (B1))))))))) :=
        nonEdgeStep_ok hNo (u := 0) (v := 2) (by decide +kernel) (⟨(hNE0).1, hv0.2.1, (hNE0).2.2.1, hv0.2.2.2⟩) hNE0
      have hNE2 : ValidRB r (nonEdgeStep db 65 0 96 B0 (nonEdgeStep db 5 0 32 B0 (nonEdgeStep db 3 0 16 B0 (R1)))) (triGStep dr 128 112 R0 (triGStep dr 64 96 R0 (triGStep dr 32 80 R0 (triGStep dr 16 64 R0 (triGStep dr 8 48 R0 (triGStep dr 4 32 R0 (triGStep dr 2 16 R0 (triGStep dr 1 0 R0 (B1))))))))) :=
        nonEdgeStep_ok hNo (u := 0) (v := 6) (by decide +kernel) (⟨(hNE1).1, hv0.2.1, (hNE1).2.2.1, hv0.2.2.2⟩) hNE1
      have hNE3 : ValidRB r (nonEdgeStep db 129 0 112 B0 (nonEdgeStep db 65 0 96 B0 (nonEdgeStep db 5 0 32 B0 (nonEdgeStep db 3 0 16 B0 (R1))))) (triGStep dr 128 112 R0 (triGStep dr 64 96 R0 (triGStep dr 32 80 R0 (triGStep dr 16 64 R0 (triGStep dr 8 48 R0 (triGStep dr 4 32 R0 (triGStep dr 2 16 R0 (triGStep dr 1 0 R0 (B1))))))))) :=
        nonEdgeStep_ok hNo (u := 0) (v := 7) (by decide +kernel) (⟨(hNE2).1, hv0.2.1, (hNE2).2.2.1, hv0.2.2.2⟩) hNE2
      have hNE4 : ValidRB r (nonEdgeStep db 6 16 32 B0 (nonEdgeStep db 129 0 112 B0 (nonEdgeStep db 65 0 96 B0 (nonEdgeStep db 5 0 32 B0 (nonEdgeStep db 3 0 16 B0 (R1)))))) (triGStep dr 128 112 R0 (triGStep dr 64 96 R0 (triGStep dr 32 80 R0 (triGStep dr 16 64 R0 (triGStep dr 8 48 R0 (triGStep dr 4 32 R0 (triGStep dr 2 16 R0 (triGStep dr 1 0 R0 (B1))))))))) :=
        nonEdgeStep_ok hNo (u := 1) (v := 2) (by decide +kernel) (⟨(hNE3).1, hv0.2.1, (hNE3).2.2.1, hv0.2.2.2⟩) hNE3
      have hNE5 : ValidRB r (nonEdgeStep db 10 16 48 B0 (nonEdgeStep db 6 16 32 B0 (nonEdgeStep db 129 0 112 B0 (nonEdgeStep db 65 0 96 B0 (nonEdgeStep db 5 0 32 B0 (nonEdgeStep db 3 0 16 B0 (R1))))))) (triGStep dr 128 112 R0 (triGStep dr 64 96 R0 (triGStep dr 32 80 R0 (triGStep dr 16 64 R0 (triGStep dr 8 48 R0 (triGStep dr 4 32 R0 (triGStep dr 2 16 R0 (triGStep dr 1 0 R0 (B1))))))))) :=
        nonEdgeStep_ok hNo (u := 1) (v := 3) (by decide +kernel) (⟨(hNE4).1, hv0.2.1, (hNE4).2.2.1, hv0.2.2.2⟩) hNE4
      have hNE6 : ValidRB r (nonEdgeStep db 130 16 112 B0 (nonEdgeStep db 10 16 48 B0 (nonEdgeStep db 6 16 32 B0 (nonEdgeStep db 129 0 112 B0 (nonEdgeStep db 65 0 96 B0 (nonEdgeStep db 5 0 32 B0 (nonEdgeStep db 3 0 16 B0 (R1)))))))) (triGStep dr 128 112 R0 (triGStep dr 64 96 R0 (triGStep dr 32 80 R0 (triGStep dr 16 64 R0 (triGStep dr 8 48 R0 (triGStep dr 4 32 R0 (triGStep dr 2 16 R0 (triGStep dr 1 0 R0 (B1))))))))) :=
        nonEdgeStep_ok hNo (u := 1) (v := 7) (by decide +kernel) (⟨(hNE5).1, hv0.2.1, (hNE5).2.2.1, hv0.2.2.2⟩) hNE5
      have hNE7 : ValidRB r (nonEdgeStep db 12 32 48 B0 (nonEdgeStep db 130 16 112 B0 (nonEdgeStep db 10 16 48 B0 (nonEdgeStep db 6 16 32 B0 (nonEdgeStep db 129 0 112 B0 (nonEdgeStep db 65 0 96 B0 (nonEdgeStep db 5 0 32 B0 (nonEdgeStep db 3 0 16 B0 (R1))))))))) (triGStep dr 128 112 R0 (triGStep dr 64 96 R0 (triGStep dr 32 80 R0 (triGStep dr 16 64 R0 (triGStep dr 8 48 R0 (triGStep dr 4 32 R0 (triGStep dr 2 16 R0 (triGStep dr 1 0 R0 (B1))))))))) :=
        nonEdgeStep_ok hNo (u := 2) (v := 3) (by decide +kernel) (⟨(hNE6).1, hv0.2.1, (hNE6).2.2.1, hv0.2.2.2⟩) hNE6
      have hNE8 : ValidRB r (nonEdgeStep db 20 32 64 B0 (nonEdgeStep db 12 32 48 B0 (nonEdgeStep db 130 16 112 B0 (nonEdgeStep db 10 16 48 B0 (nonEdgeStep db 6 16 32 B0 (nonEdgeStep db 129 0 112 B0 (nonEdgeStep db 65 0 96 B0 (nonEdgeStep db 5 0 32 B0 (nonEdgeStep db 3 0 16 B0 (R1)))))))))) (triGStep dr 128 112 R0 (triGStep dr 64 96 R0 (triGStep dr 32 80 R0 (triGStep dr 16 64 R0 (triGStep dr 8 48 R0 (triGStep dr 4 32 R0 (triGStep dr 2 16 R0 (triGStep dr 1 0 R0 (B1))))))))) :=
        nonEdgeStep_ok hNo (u := 2) (v := 4) (by decide +kernel) (⟨(hNE7).1, hv0.2.1, (hNE7).2.2.1, hv0.2.2.2⟩) hNE7
      have hNE9 : ValidRB r (nonEdgeStep db 24 48 64 B0 (nonEdgeStep db 20 32 64 B0 (nonEdgeStep db 12 32 48 B0 (nonEdgeStep db 130 16 112 B0 (nonEdgeStep db 10 16 48 B0 (nonEdgeStep db 6 16 32 B0 (nonEdgeStep db 129 0 112 B0 (nonEdgeStep db 65 0 96 B0 (nonEdgeStep db 5 0 32 B0 (nonEdgeStep db 3 0 16 B0 (R1))))))))))) (triGStep dr 128 112 R0 (triGStep dr 64 96 R0 (triGStep dr 32 80 R0 (triGStep dr 16 64 R0 (triGStep dr 8 48 R0 (triGStep dr 4 32 R0 (triGStep dr 2 16 R0 (triGStep dr 1 0 R0 (B1))))))))) :=
        nonEdgeStep_ok hNo (u := 3) (v := 4) (by decide +kernel) (⟨(hNE8).1, hv0.2.1, (hNE8).2.2.1, hv0.2.2.2⟩) hNE8
      have hNE10 : ValidRB r (nonEdgeStep db 40 48 80 B0 (nonEdgeStep db 24 48 64 B0 (nonEdgeStep db 20 32 64 B0 (nonEdgeStep db 12 32 48 B0 (nonEdgeStep db 130 16 112 B0 (nonEdgeStep db 10 16 48 B0 (nonEdgeStep db 6 16 32 B0 (nonEdgeStep db 129 0 112 B0 (nonEdgeStep db 65 0 96 B0 (nonEdgeStep db 5 0 32 B0 (nonEdgeStep db 3 0 16 B0 (R1)))))))))))) (triGStep dr 128 112 R0 (triGStep dr 64 96 R0 (triGStep dr 32 80 R0 (triGStep dr 16 64 R0 (triGStep dr 8 48 R0 (triGStep dr 4 32 R0 (triGStep dr 2 16 R0 (triGStep dr 1 0 R0 (B1))))))))) :=
        nonEdgeStep_ok hNo (u := 3) (v := 5) (by decide +kernel) (⟨(hNE9).1, hv0.2.1, (hNE9).2.2.1, hv0.2.2.2⟩) hNE9
      have hNE11 : ValidRB r (nonEdgeStep db 48 64 80 B0 (nonEdgeStep db 40 48 80 B0 (nonEdgeStep db 24 48 64 B0 (nonEdgeStep db 20 32 64 B0 (nonEdgeStep db 12 32 48 B0 (nonEdgeStep db 130 16 112 B0 (nonEdgeStep db 10 16 48 B0 (nonEdgeStep db 6 16 32 B0 (nonEdgeStep db 129 0 112 B0 (nonEdgeStep db 65 0 96 B0 (nonEdgeStep db 5 0 32 B0 (nonEdgeStep db 3 0 16 B0 (R1))))))))))))) (triGStep dr 128 112 R0 (triGStep dr 64 96 R0 (triGStep dr 32 80 R0 (triGStep dr 16 64 R0 (triGStep dr 8 48 R0 (triGStep dr 4 32 R0 (triGStep dr 2 16 R0 (triGStep dr 1 0 R0 (B1))))))))) :=
        nonEdgeStep_ok hNo (u := 4) (v := 5) (by decide +kernel) (⟨(hNE10).1, hv0.2.1, (hNE10).2.2.1, hv0.2.2.2⟩) hNE10
      have hNE12 : ValidRB r (nonEdgeStep db 80 64 96 B0 (nonEdgeStep db 48 64 80 B0 (nonEdgeStep db 40 48 80 B0 (nonEdgeStep db 24 48 64 B0 (nonEdgeStep db 20 32 64 B0 (nonEdgeStep db 12 32 48 B0 (nonEdgeStep db 130 16 112 B0 (nonEdgeStep db 10 16 48 B0 (nonEdgeStep db 6 16 32 B0 (nonEdgeStep db 129 0 112 B0 (nonEdgeStep db 65 0 96 B0 (nonEdgeStep db 5 0 32 B0 (nonEdgeStep db 3 0 16 B0 (R1)))))))))))))) (triGStep dr 128 112 R0 (triGStep dr 64 96 R0 (triGStep dr 32 80 R0 (triGStep dr 16 64 R0 (triGStep dr 8 48 R0 (triGStep dr 4 32 R0 (triGStep dr 2 16 R0 (triGStep dr 1 0 R0 (B1))))))))) :=
        nonEdgeStep_ok hNo (u := 4) (v := 6) (by decide +kernel) (⟨(hNE11).1, hv0.2.1, (hNE11).2.2.1, hv0.2.2.2⟩) hNE11
      have hNE13 : ValidRB r (nonEdgeStep db 96 80 96 B0 (nonEdgeStep db 80 64 96 B0 (nonEdgeStep db 48 64 80 B0 (nonEdgeStep db 40 48 80 B0 (nonEdgeStep db 24 48 64 B0 (nonEdgeStep db 20 32 64 B0 (nonEdgeStep db 12 32 48 B0 (nonEdgeStep db 130 16 112 B0 (nonEdgeStep db 10 16 48 B0 (nonEdgeStep db 6 16 32 B0 (nonEdgeStep db 129 0 112 B0 (nonEdgeStep db 65 0 96 B0 (nonEdgeStep db 5 0 32 B0 (nonEdgeStep db 3 0 16 B0 (R1))))))))))))))) (triGStep dr 128 112 R0 (triGStep dr 64 96 R0 (triGStep dr 32 80 R0 (triGStep dr 16 64 R0 (triGStep dr 8 48 R0 (triGStep dr 4 32 R0 (triGStep dr 2 16 R0 (triGStep dr 1 0 R0 (B1))))))))) :=
        nonEdgeStep_ok hNo (u := 5) (v := 6) (by decide +kernel) (⟨(hNE12).1, hv0.2.1, (hNE12).2.2.1, hv0.2.2.2⟩) hNE12
      have hNE14 : ValidRB r (nonEdgeStep db 160 80 112 B0 (nonEdgeStep db 96 80 96 B0 (nonEdgeStep db 80 64 96 B0 (nonEdgeStep db 48 64 80 B0 (nonEdgeStep db 40 48 80 B0 (nonEdgeStep db 24 48 64 B0 (nonEdgeStep db 20 32 64 B0 (nonEdgeStep db 12 32 48 B0 (nonEdgeStep db 130 16 112 B0 (nonEdgeStep db 10 16 48 B0 (nonEdgeStep db 6 16 32 B0 (nonEdgeStep db 129 0 112 B0 (nonEdgeStep db 65 0 96 B0 (nonEdgeStep db 5 0 32 B0 (nonEdgeStep db 3 0 16 B0 (R1)))))))))))))))) (triGStep dr 128 112 R0 (triGStep dr 64 96 R0 (triGStep dr 32 80 R0 (triGStep dr 16 64 R0 (triGStep dr 8 48 R0 (triGStep dr 4 32 R0 (triGStep dr 2 16 R0 (triGStep dr 1 0 R0 (B1))))))))) :=
        nonEdgeStep_ok hNo (u := 5) (v := 7) (by decide +kernel) (⟨(hNE13).1, hv0.2.1, (hNE13).2.2.1, hv0.2.2.2⟩) hNE13
      have hNE15 : ValidRB r (nonEdgeStep db 192 96 112 B0 (nonEdgeStep db 160 80 112 B0 (nonEdgeStep db 96 80 96 B0 (nonEdgeStep db 80 64 96 B0 (nonEdgeStep db 48 64 80 B0 (nonEdgeStep db 40 48 80 B0 (nonEdgeStep db 24 48 64 B0 (nonEdgeStep db 20 32 64 B0 (nonEdgeStep db 12 32 48 B0 (nonEdgeStep db 130 16 112 B0 (nonEdgeStep db 10 16 48 B0 (nonEdgeStep db 6 16 32 B0 (nonEdgeStep db 129 0 112 B0 (nonEdgeStep db 65 0 96 B0 (nonEdgeStep db 5 0 32 B0 (nonEdgeStep db 3 0 16 B0 (R1))))))))))))))))) (triGStep dr 128 112 R0 (triGStep dr 64 96 R0 (triGStep dr 32 80 R0 (triGStep dr 16 64 R0 (triGStep dr 8 48 R0 (triGStep dr 4 32 R0 (triGStep dr 2 16 R0 (triGStep dr 1 0 R0 (B1))))))))) :=
        nonEdgeStep_ok hNo (u := 6) (v := 7) (by decide +kernel) (⟨(hNE14).1, hv0.2.1, (hNE14).2.2.1, hv0.2.2.2⟩) hNE14
      set B2 := triGStep dr 128 112 R0 (triGStep dr 64 96 R0 (triGStep dr 32 80 R0 (triGStep dr 16 64 R0 (triGStep dr 8 48 R0 (triGStep dr 4 32 R0 (triGStep dr 2 16 R0 (triGStep dr 1 0 R0 (B1))))))))
      set R2 := nonEdgeStep db 192 96 112 B0 (nonEdgeStep db 160 80 112 B0 (nonEdgeStep db 96 80 96 B0 (nonEdgeStep db 80 64 96 B0 (nonEdgeStep db 48 64 80 B0 (nonEdgeStep db 40 48 80 B0 (nonEdgeStep db 24 48 64 B0 (nonEdgeStep db 20 32 64 B0 (nonEdgeStep db 12 32 48 B0 (nonEdgeStep db 130 16 112 B0 (nonEdgeStep db 10 16 48 B0 (nonEdgeStep db 6 16 32 B0 (nonEdgeStep db 129 0 112 B0 (nonEdgeStep db 65 0 96 B0 (nonEdgeStep db 5 0 32 B0 (nonEdgeStep db 3 0 16 B0 (R1))))))))))))))))
      have hMid : ValidRB r R2 B2 := hNE15
      cases hc1 : Nat.beq (Nat.land R2 B2) 0 with
      | false => exact validRB_conflict hMid hc1
      | true =>
        dsimp only
        set dcMid := Nat.lor dc (foldCols16 (Nat.lor (Nat.xor R2 R0) (Nat.xor B2 B0)))
        cases Nat.beq (Nat.land dcMid 254) 0 with
        | true => exact hMid
        | false =>
          dsimp only
          have hg1 := gacStep_ok (dc := dcMid) (acc := some (R2, B2)) ⟨1, by decide⟩ (by decide) hMid hv1 hMid
          have hg2 := gacStep_ok (dc := dcMid) ⟨2, by decide⟩ (by decide) hMid (hvj ⟨2, by decide⟩ (by decide) (by decide)) hg1
          have hg3 := gacStep_ok (dc := dcMid) ⟨3, by decide⟩ (by decide) hMid (hvj ⟨3, by decide⟩ (by decide) (by decide)) hg2
          have hg4 := gacStep_ok (dc := dcMid) ⟨4, by decide⟩ (by decide) hMid (hvj ⟨4, by decide⟩ (by decide) (by decide)) hg3
          have hg5 := gacStep_ok (dc := dcMid) ⟨5, by decide⟩ (by decide) hMid (hvj ⟨5, by decide⟩ (by decide) (by decide)) hg4
          have hg6 := gacStep_ok (dc := dcMid) ⟨6, by decide⟩ (by decide) hMid (hvj ⟨6, by decide⟩ (by decide) (by decide)) hg5
          have hg7 := gacStep_ok (dc := dcMid) ⟨7, by decide⟩ (by decide) hMid (hvj ⟨7, by decide⟩ (by decide) (by decide)) hg6
          dsimp only at hg7
          cases hg_eq : gacStep dcMid vj 7 R2 B2 (gacStep dcMid vj 6 R2 B2 (gacStep dcMid vj 5 R2 B2
            (gacStep dcMid vj 4 R2 B2 (gacStep dcMid vj 3 R2 B2 (gacStep dcMid vj 2 R2 B2 (gacStep dcMid v1 1 R2 B2 (some (R2, B2)))))))) with
          | none => rw [hg_eq] at hg7; exact hg7
          | some p =>
            rcases p with ⟨Rf, Bf⟩
            rw [hg_eq] at hg7; dsimp [OptValidPair] at hg7; dsimp only
            cases hc2 : Nat.beq (Nat.land Rf Bf) 0 with
            | false => exact validRB_conflict hg7 hc2
            | true => exact hg7

private lemma propPacked_ok {r : Fin 8 → Fin 16 → Bool} (hNo : ¬ HasClique r)
    {v1 vj : Nat}
    (hv1 : v1.testBit (colWord (fun i => r i 1)) = true)
    (hvj : ∀ j : Fin 16, 2 ≤ j.val → j.val ≤ 7 → vj.testBit (colWord (fun i => r i j)) = true) :
    ∀ cap dr db dc R B, ValidRB r R B → OptValid5 r (propPacked v1 vj cap dr db dc R B)
  | 0, _, _, _, _, _, hv => hv
  | cap + 1, dr, db, dc, R, B, hv => by
    unfold propPacked
    cases Nat.beq (Nat.lor dr (Nat.lor db dc)) 0 with
    | true => exact hv
    | false =>
      dsimp only
      have hs := sweepPacked_ok hNo (dr := dr) (db := db) (dc := dc) hv1 hvj hv
      cases hs_eq : sweepPacked v1 vj dr db dc R B with
      | none => rw [hs_eq] at hs; exact hs
      | some q =>
        rcases q with ⟨dr2, db2, dc2, R2, B2⟩
        rw [hs_eq] at hs; dsimp [OptValid5] at hs
        exact propPacked_ok hNo hv1 hvj cap dr2 db2 dc2 R2 B2 hs

private lemma checkPacked_ok {r : Fin 8 → Fin 16 → Bool} (hNo : ¬ HasClique r)
    {v1 vj cap : Nat}
    (hv1 : v1.testBit (colWord (fun i => r i 1)) = true)
    (hvj : ∀ j : Fin 16, 2 ≤ j.val → j.val ≤ 7 → vj.testBit (colWord (fun i => r i j)) = true) :
    ∀ depth dr db dc R B bs, ValidRB r R B → (checkPacked v1 vj cap depth dr db dc R B bs).1 = true → False
  | 0, _, _, _, _, _, _, _, h => by simp [checkPacked] at h
  | depth + 1, dr, db, dc, R, B, bs, hv, h => by
    unfold checkPacked at h
    rcases hbs : bsByte bs with ⟨tok, bs1⟩
    rw [hbs] at h
    cases tok with
    | zero =>
      dsimp only at h
      have hp := propPacked_ok hNo hv1 hvj cap dr db dc R B hv
      cases hp_eq : propPacked v1 vj cap dr db dc R B with
      | none => rw [hp_eq] at hp; exact hp
      | some _ => rw [hp_eq] at h; simp at h
    | succ v =>
      dsimp only at h
      cases hlt : decide (v < 128) with
      | false => rw [hlt] at h; simp at h
      | true =>
        rw [hlt] at h; dsimp only at h
        have hv_lt : v < 128 := of_decide_eq_true hlt
        have hp := propPacked_ok hNo hv1 hvj cap dr db dc R B hv
        cases hp_eq : propPacked v1 vj cap dr db dc R B with
        | none => rw [hp_eq] at hp; exact hp
        | some q =>
          rcases q with ⟨dr2, db2, dc2, R2, B2⟩
          rw [hp_eq] at hp h; dsimp [OptValid5] at hp; dsimp only at h
          let iv : Fin 8 := ⟨v / 16, by omega⟩
          let jv : Fin 16 := ⟨v % 16, by omega⟩
          have hvbit_lt : Nat.shiftLeft 1 v < 2 ^ 128 := by
            change 1 <<< v < 2 ^ 128
            rw [Nat.shiftLeft_eq, one_mul]
            exact Nat.pow_lt_pow_right (by decide) hv_lt
          cases hcL : checkPacked v1 vj cap depth
              (Nat.lor dr2 (Nat.shiftLeft 1 (Nat.shiftRight v 4))) db2
              (Nat.lor dc2 (Nat.land (Nat.shiftLeft 1 (Nat.land v 15)) 254))
              (Nat.lor R2 (Nat.shiftLeft 1 v)) B2 bs1 with
          | mk bL bs2 =>
            rw [hcL] at h
            cases bL with
            | false => simp at h
            | true =>
              dsimp only at h
              cases hr_iv : r iv jv with
              | true =>
                have hvR : ValidRB r (Nat.lor R2 (Nat.shiftLeft 1 v)) B2 := by
                  apply validRB_lor_R hp hvbit_lt
                  intro i0 j0 htb
                  change (1 <<< v).testBit (i0.val * 16 + j0.val) = true at htb
                  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, decide_eq_true_eq] at htb
                  have hi0 : i0 = iv := Fin.ext (by dsimp [iv]; have := j0.isLt; omega)
                  have hj0 : j0 = jv := Fin.ext (by dsimp [jv]; have := j0.isLt; omega)
                  rw [hi0, hj0]; exact hr_iv
                exact checkPacked_ok hNo hv1 hvj depth _ _ _ _ _ bs1 hvR (congrArg Prod.fst hcL)
              | false =>
                have hvB : ValidRB r R2 (Nat.lor B2 (Nat.shiftLeft 1 v)) := by
                  apply validRB_lor_B hp hvbit_lt
                  intro i0 j0 htb
                  change (1 <<< v).testBit (i0.val * 16 + j0.val) = true at htb
                  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, decide_eq_true_eq] at htb
                  have hi0 : i0 = iv := Fin.ext (by dsimp [iv]; have := j0.isLt; omega)
                  have hj0 : j0 = jv := Fin.ext (by dsimp [jv]; have := j0.isLt; omega)
                  rw [hi0, hj0]; exact hr_iv
                exact checkPacked_ok hNo hv1 hvj depth _ _ _ _ _ bs2 hvB h

-- ============================================================================
-- Symmetry & H2 Bridge
-- ============================================================================

private def getAt (p : List Nat) (i : Nat) : Nat := p.getD i 0

private def checkAuto (n mask : Nat) (p : List Nat) : Bool :=
  (List.range n).all fun i =>
    decide (getAt p i < n) &&
    (List.range n).all fun j =>
      if i == j then true
      else (getAt p i != getAt p j) && (symEdge mask (getAt p i) (getAt p j) == symEdge mask i j)

private lemma checkAuto_lt {n mask : Nat} {p : List Nat} (hc : checkAuto n mask p = true)
    {i : Nat} (hi : i < n) : getAt p i < n := by
  have h1 := List.all_eq_true.mp hc i (List.mem_range.mpr hi)
  rw [Bool.and_eq_true] at h1
  exact of_decide_eq_true h1.1

private lemma checkAuto_isAuto {n mask : Nat} {p : List Nat} (hc : checkAuto n mask p = true) :
    IsAuto n mask (fun i => ⟨getAt p i.val, checkAuto_lt hc i.isLt⟩) := by
  have hpair : ∀ i j : Fin n, i ≠ j →
      getAt p i.val ≠ getAt p j.val ∧
      symEdge mask (getAt p i.val) (getAt p j.val) = symEdge mask i.val j.val := by
    intro i j hij
    have h1 := List.all_eq_true.mp hc i.val (List.mem_range.mpr i.isLt)
    rw [Bool.and_eq_true] at h1
    have h2 := List.all_eq_true.mp h1.2 j.val (List.mem_range.mpr j.isLt)
    have hne : (i.val == j.val) = false := beq_false_of_ne (fun h => hij (Fin.ext h))
    rw [hne] at h2
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at h2
    exact h2
  refine ⟨fun i j hij => ?_, fun i j hij => (hpair i j hij).2⟩
  by_contra hne
  exact (hpair i j hne).1 (congrArg Fin.val hij)

private lemma isAuto_id (n mask : Nat) : IsAuto n mask id :=
  ⟨Function.injective_id, fun _ _ _ => rfl⟩

private def rotations (k i : Fin 8) : Fin 8 := i + k
private def reflections (k i : Fin 8) : Fin 8 := k - i

private lemma dihedral_auto : ∀ k : Fin 8,
    IsAuto 8 g8Mask (rotations k) ∧ IsAuto 8 g8Mask (reflections k) := by
  unfold IsAuto Function.Injective
  decide +kernel

private def rAut1 : List Nat := [1, 5, 0, 7, 2, 6, 3, 4, 14, 15, 11, 8, 13, 10, 9, 12]
private def rAut2 : List Nat := [2, 0, 4, 6, 7, 1, 5, 3, 11, 14, 13, 10, 15, 12, 8, 9]
private def rAut3 : List Nat := [3, 7, 6, 0, 5, 4, 2, 1, 12, 10, 9, 15, 8, 14, 13, 11]
private def rAut4 : List Nat := [4, 2, 7, 5, 3, 0, 1, 6, 10, 8, 12, 13, 9, 15, 11, 14]
private def rAut5 : List Nat := [5, 6, 1, 4, 0, 3, 7, 2, 9, 12, 8, 14, 10, 11, 15, 13]
private def rAut6 : List Nat := [6, 3, 5, 2, 1, 7, 4, 0, 15, 13, 14, 9, 11, 8, 12, 10]
private def rAut7 : List Nat := [7, 4, 3, 1, 6, 2, 0, 5, 13, 11, 15, 12, 14, 9, 10, 8]

private lemma rAut1_ok : checkAuto 16 g16Mask rAut1 = true := by decide +kernel
private lemma rAut2_ok : checkAuto 16 g16Mask rAut2 = true := by decide +kernel
private lemma rAut3_ok : checkAuto 16 g16Mask rAut3 = true := by decide +kernel
private lemma rAut4_ok : checkAuto 16 g16Mask rAut4 = true := by decide +kernel
private lemma rAut5_ok : checkAuto 16 g16Mask rAut5 = true := by decide +kernel
private lemma rAut6_ok : checkAuto 16 g16Mask rAut6 = true := by decide +kernel
private lemma rAut7_ok : checkAuto 16 g16Mask rAut7 = true := by decide +kernel

private lemma right_aut_col0 (j : Fin 16) (hj1 : 1 ≤ j.val) (hj7 : j.val ≤ 7) :
    ∃ q : Fin 16 → Fin 16, IsAuto 16 g16Mask q ∧ q 0 = j := by
  rcases j with ⟨jv, hjv⟩
  dsimp only at hj1 hj7
  interval_cases jv
  · exact ⟨_, checkAuto_isAuto rAut1_ok, rfl⟩
  · exact ⟨_, checkAuto_isAuto rAut2_ok, rfl⟩
  · exact ⟨_, checkAuto_isAuto rAut3_ok, rfl⟩
  · exact ⟨_, checkAuto_isAuto rAut4_ok, rfl⟩
  · exact ⟨_, checkAuto_isAuto rAut5_ok, rfl⟩
  · exact ⟨_, checkAuto_isAuto rAut6_ok, rfl⟩
  · exact ⟨_, checkAuto_isAuto rAut7_ok, rfl⟩

private def extRows (r : Fin 8 → Fin 16 → Bool) (i j : Nat) : Bool :=
  if h : i < 8 ∧ j < 16 then r ⟨i, h.1⟩ ⟨j, h.2⟩ else false

private def allCols : List (Nat × Nat) :=
  (List.range 16).flatMap fun j => (List.range 8).map fun i => (i, j)

private def col1List : List (Nat × Nat) := (List.range 8).map fun i => (i, 1)
private def rest15 : List (Nat × Nat) := ((List.range 16).drop 1).flatMap fun j => (List.range 8).map fun i => (i, j)
private def rest14 : List (Nat × Nat) := ((List.range 16).drop 2).flatMap fun j => (List.range 8).map fun i => (i, j)

private lemma lexCol_lt (f : Nat → Nat → Bool) : ∀ L : List (Nat × Nat), lexCol L f < 2 ^ L.length
  | [] => by simp [lexCol]
  | (i, j) :: t => by
    have ih := lexCol_lt f t
    simp only [lexCol, List.length_cons, pow_succ']
    split <;> omega

private lemma lexCol_append (f : Nat → Nat → Bool) :
    ∀ L1 L2 : List (Nat × Nat), lexCol (L1 ++ L2) f = lexCol L1 f * 2 ^ L2.length + lexCol L2 f
  | [], L2 => by simp [lexCol]
  | (i, j) :: t, L2 => by
    simp only [List.cons_append, lexCol, List.length_append, pow_add, lexCol_append f t L2]
    split <;> ring

private lemma lexCol_col_eq (r : Fin 8 → Fin 16 → Bool) (c : Fin 16) :
    lexCol ((List.range 8).map fun i => (i, c.val)) (extRows r) = colWord (fun i => r i c) := by
  unfold colWord col0List
  have haux : ∀ L : List Nat, (∀ i ∈ L, i < 8) →
      lexCol (L.map fun i => (i, c.val)) (extRows r) =
      lexCol (L.map fun i => (i, 0)) (fun i _ => r (Fin.ofNat 8 i) c) := by
    intro L
    induction L with
    | nil => intro _; rfl
    | cons a t ih =>
      intro hall
      have ha : a < 8 := hall a List.mem_cons_self
      have ht : ∀ i ∈ t, i < 8 := fun i hi => hall i (List.mem_cons_of_mem _ hi)
      simp only [List.map_cons, lexCol, List.length_map, ih ht]
      have hcond : a < 8 ∧ c.val < 16 := ⟨ha, c.isLt⟩
      have hfin : (⟨a, ha⟩ : Fin 8) = Fin.ofNat 8 a := Fin.ext (Nat.mod_eq_of_lt ha).symm
      unfold extRows
      simp only [dif_pos hcond, hfin]
  exact haux (List.range 8) (fun _ hi => List.mem_range.mp hi)

private lemma col0_mono {r1 r2 : Fin 8 → Fin 16 → Bool}
    (h : lexCol allCols (extRows r1) ≤ lexCol allCols (extRows r2)) :
    colWord (fun i => r1 i 0) ≤ colWord (fun i => r2 i 0) := by
  change lexCol (col0List ++ rest15) (extRows r1) ≤ lexCol (col0List ++ rest15) (extRows r2) at h
  have hlen : rest15.length = 120 := by decide +kernel
  rw [lexCol_append, lexCol_append, hlen] at h
  have hc1 : lexCol col0List (extRows r1) = colWord (fun i => r1 i 0) := lexCol_col_eq r1 0
  have hc2 : lexCol col0List (extRows r2) = colWord (fun i => r2 i 0) := lexCol_col_eq r2 0
  rw [hc1, hc2] at h
  have hlt := lexCol_lt (extRows r2) rest15
  rw [hlen] at hlt
  omega

private lemma col1_mono {r1 r2 : Fin 8 → Fin 16 → Bool}
    (h : lexCol allCols (extRows r1) ≤ lexCol allCols (extRows r2))
    (h0 : colWord (fun i => r1 i 0) = colWord (fun i => r2 i 0)) :
    colWord (fun i => r1 i 1) ≤ colWord (fun i => r2 i 1) := by
  change lexCol (col0List ++ (col1List ++ rest14)) (extRows r1) ≤
         lexCol (col0List ++ (col1List ++ rest14)) (extRows r2) at h
  have hlen14 : rest14.length = 112 := by decide +kernel
  have hlen15 : (col1List ++ rest14).length = 120 := by decide +kernel
  rw [lexCol_append (L1 := col0List), lexCol_append (L1 := col0List), hlen15,
      lexCol_append (L1 := col1List), lexCol_append (L1 := col1List), hlen14] at h
  have hc10 : lexCol col0List (extRows r1) = colWord (fun i => r1 i 0) := lexCol_col_eq r1 0
  have hc20 : lexCol col0List (extRows r2) = colWord (fun i => r2 i 0) := lexCol_col_eq r2 0
  have hc11 : lexCol col1List (extRows r1) = colWord (fun i => r1 i 1) := lexCol_col_eq r1 1
  have hc21 : lexCol col1List (extRows r2) = colWord (fun i => r2 i 1) := lexCol_col_eq r2 1
  rw [hc10, hc20, hc11, hc21, h0] at h
  have hlt := lexCol_lt (extRows r2) rest14
  rw [hlen14] at hlt
  omega

private def rotWord (k : Fin 8) (w : Nat) : Nat :=
  colWord (fun i => w.testBit (7 - (rotations k i).val))

private def reflWord (k : Fin 8) (w : Nat) : Nat :=
  colWord (fun i => w.testBit (7 - (reflections k i).val))

private lemma colWord_rot (c : Fin 8 → Bool) (k : Fin 8) :
    colWord (fun i => c (rotations k i)) = rotWord k (colWord c) := by
  unfold rotWord; congr 1; funext i; exact (colWord_testBit c (rotations k i)).symm

private lemma colWord_refl (c : Fin 8 → Bool) (k : Fin 8) :
    colWord (fun i => c (reflections k i)) = reflWord k (colWord c) := by
  unfold reflWord; congr 1; funext i; exact (colWord_testBit c (reflections k i)).symm

private def checkColMeta (col0 v1 vj initR initB : Nat) : Bool :=
  decide (initR < 2 ^ 128) && decide (initB < 2 ^ 128) &&
  ((List.range 8).all fun i => (List.range 16).all fun j =>
    (!initR.testBit (i * 16 + j) || ((j == 0) && col0.testBit (7 - i))) &&
    (!initB.testBit (i * 16 + j) || ((j == 0) && !col0.testBit (7 - i)))) &&
  ((List.range 256).all fun w =>
    let okJ := (List.range 8).all fun k =>
      decide (rotWord (Fin.ofNat 8 k) w ≤ col0) && decide (reflWord (Fin.ofNat 8 k) w ≤ col0)
    let ok1 := okJ && (List.range 8).all fun k =>
      (!(rotWord (Fin.ofNat 8 k) col0 == col0) || decide (rotWord (Fin.ofNat 8 k) w ≤ w)) &&
      (!(reflWord (Fin.ofNat 8 k) col0 == col0) || decide (reflWord (Fin.ofNat 8 k) w ≤ w))
    (!okJ || vj.testBit w) && (!ok1 || v1.testBit w))

private structure NodeRefuted (v1 vj R B : Nat) : Prop where
  run : ∀ {r : Fin 8 → Fin 16 → Bool}, ¬ HasClique r →
    v1.testBit (colWord (fun i => r i 1)) = true →
    (∀ j : Fin 16, 2 ≤ j.val → j.val ≤ 7 → vj.testBit (colWord (fun i => r i j)) = true) →
    ValidRB r R B → False

private lemma leafNode_ok {v1 vj cap dr db dc R B : Nat} {cert : List Nat}
    (hc : (checkPacked v1 vj cap 128 dr db dc R B (.mk 0 0 cert)).1 = true) :
    NodeRefuted v1 vj R B :=
  ⟨fun hNo hv1 hvj hv => checkPacked_ok hNo hv1 hvj 128 dr db dc R B (.mk 0 0 cert) hv hc⟩

private lemma branchNode_ok {v1 vj R B R1 B1 : Nat} (iv : Fin 8) (jv : Fin 16)
    (hR1 : R1 = Nat.lor R (Nat.shiftLeft 1 (iv.val * 16 + jv.val)))
    (hB1 : B1 = Nat.lor B (Nat.shiftLeft 1 (iv.val * 16 + jv.val)))
    (hT : NodeRefuted v1 vj R1 B)
    (hF : NodeRefuted v1 vj R B1) :
    NodeRefuted v1 vj R B := ⟨by
  intro r hNo hv1 hvj hv
  have hlt : Nat.shiftLeft 1 (iv.val * 16 + jv.val) < 2 ^ 128 := by
    change 1 <<< (iv.val * 16 + jv.val) < 2 ^ 128
    rw [Nat.shiftLeft_eq, one_mul]
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  cases hr : r iv jv with
  | true =>
    apply hT.run hNo hv1 hvj
    rw [hR1]
    apply validRB_lor_R hv hlt
    intro i0 j0 htb
    change (1 <<< (iv.val * 16 + jv.val)).testBit (i0.val * 16 + j0.val) = true at htb
    rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, decide_eq_true_eq] at htb
    have hi0 : i0 = iv := Fin.ext (by have := j0.isLt; omega)
    have hj0 : j0 = jv := Fin.ext (by have := j0.isLt; omega)
    rw [hi0, hj0]; exact hr
  | false =>
    apply hF.run hNo hv1 hvj
    rw [hB1]
    apply validRB_lor_B hv hlt
    intro i0 j0 htb
    change (1 <<< (iv.val * 16 + jv.val)).testBit (i0.val * 16 + j0.val) = true at htb
    rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, decide_eq_true_eq] at htb
    have hi0 : i0 = iv := Fin.ext (by have := j0.isLt; omega)
    have hj0 : j0 = jv := Fin.ext (by have := j0.isLt; omega)
    rw [hi0, hj0]; exact hr⟩

private lemma refute_col {col0 v1 vj initR initB : Nat}
    (hmeta : checkColMeta col0 v1 vj initR initB = true)
    (href : NodeRefuted v1 vj initR initB)
    (r : Fin 8 → Fin 16 → Bool)
    (hmax : ∀ p q, IsAuto 8 g8Mask p → IsAuto 16 g16Mask q →
      lexCol allCols (extRows (fun i j => r (p i) (q j))) ≤ lexCol allCols (extRows r))
    (hcol0 : colWord (fun i => r i 0) = col0) :
    HasClique r := by
  by_contra hNo
  unfold checkColMeta at hmeta
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hmeta
  rcases hmeta with ⟨⟨⟨hR_lt, hB_lt⟩, hinit⟩, hmasks⟩
  have hv0 : ValidRB r initR initB := by
    refine ⟨hR_lt, hB_lt, ?_, ?_⟩
    · intro i j hij
      have h1 := List.all_eq_true.mp (List.all_eq_true.mp hinit i.val (List.mem_range.mpr i.isLt)) j.val (List.mem_range.mpr j.isLt)
      rw [Bool.and_eq_true] at h1
      have hr1 := h1.1
      rw [hij] at hr1
      simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at hr1
      have hj0 : j = 0 := Fin.ext hr1.1
      subst hj0
      rw [← colWord_testBit (fun k => r k 0) i, hcol0]
      exact hr1.2
    · intro i j hij
      have h1 := List.all_eq_true.mp (List.all_eq_true.mp hinit i.val (List.mem_range.mpr i.isLt)) j.val (List.mem_range.mpr j.isLt)
      rw [Bool.and_eq_true] at h1
      have hb1 := h1.2
      rw [hij] at hb1
      simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hb1
      have hj0 : j = 0 := Fin.ext hb1.1
      subst hj0
      rw [← colWord_testBit (fun k => r k 0) i, hcol0]
      exact hb1.2
  have hj_bound : ∀ (j : Fin 16), 1 ≤ j.val → j.val ≤ 7 →
      (List.range 8).all (fun k =>
        decide (rotWord (Fin.ofNat 8 k) (colWord (fun i => r i j)) ≤ col0) &&
        decide (reflWord (Fin.ofNat 8 k) (colWord (fun i => r i j)) ≤ col0)) = true := by
    intro j hj1 hj7
    obtain ⟨q, hq, hq0⟩ := right_aut_col0 j hj1 hj7
    rw [List.all_eq_true]
    intro k hk
    let kf : Fin 8 := Fin.ofNat 8 k
    have hrot := col0_mono (hmax (rotations kf) q (dihedral_auto kf).1 hq)
    have hrefl := col0_mono (hmax (reflections kf) q (dihedral_auto kf).2 hq)
    rw [hq0, colWord_rot (fun i => r i j) kf, hcol0] at hrot
    rw [hq0, colWord_refl (fun i => r i j) kf, hcol0] at hrefl
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hrot, hrefl⟩
  have hvj : ∀ j : Fin 16, 2 ≤ j.val → j.val ≤ 7 → vj.testBit (colWord (fun i => r i j)) = true := by
    intro j hj2 hj7
    have hm := List.all_eq_true.mp hmasks (colWord (fun i => r i j)) (List.mem_range.mpr (colWord_lt _))
    rw [Bool.and_eq_true] at hm
    have hm1 := hm.1
    rw [hj_bound j (by omega) hj7] at hm1
    simpa using hm1
  have hv1 : v1.testBit (colWord (fun i => r i 1)) = true := by
    have hm := List.all_eq_true.mp hmasks (colWord (fun i => r i 1)) (List.mem_range.mpr (colWord_lt _))
    rw [Bool.and_eq_true] at hm
    have hm2 := hm.2
    have hok1 : ((List.range 8).all (fun k =>
        decide (rotWord (Fin.ofNat 8 k) (colWord (fun i => r i 1)) ≤ col0) &&
        decide (reflWord (Fin.ofNat 8 k) (colWord (fun i => r i 1)) ≤ col0)) &&
      (List.range 8).all (fun k =>
        (!(rotWord (Fin.ofNat 8 k) col0 == col0) || decide (rotWord (Fin.ofNat 8 k) (colWord (fun i => r i 1)) ≤ colWord (fun i => r i 1))) &&
        (!(reflWord (Fin.ofNat 8 k) col0 == col0) || decide (reflWord (Fin.ofNat 8 k) (colWord (fun i => r i 1)) ≤ colWord (fun i => r i 1))))) = true := by
      rw [Bool.and_eq_true]
      refine ⟨hj_bound 1 (by decide) (by decide), ?_⟩
      rw [List.all_eq_true]
      intro k _
      let kf : Fin 8 := Fin.ofNat 8 k
      rw [Bool.and_eq_true]
      constructor
      · cases heq : (rotWord kf col0 == col0)
        · simp
        · simp only [Bool.not_true, Bool.false_or, decide_eq_true_eq]
          have h0eq : colWord (fun i => r (rotations kf i) ((id : Fin 16 → Fin 16) 0)) = colWord (fun i => r i 0) := by
            change colWord (fun i => r (rotations kf i) 0) = _
            rw [colWord_rot (fun i => r i 0) kf, hcol0]; exact beq_iff_eq.mp heq
          have h1m := col1_mono (hmax (rotations kf) id (dihedral_auto kf).1 (isAuto_id 16 g16Mask)) h0eq
          change colWord (fun i => r (rotations kf i) 1) ≤ _ at h1m
          rwa [colWord_rot (fun i => r i 1) kf] at h1m
      · cases heq : (reflWord kf col0 == col0)
        · simp
        · simp only [Bool.not_true, Bool.false_or, decide_eq_true_eq]
          have h0eq : colWord (fun i => r (reflections kf i) ((id : Fin 16 → Fin 16) 0)) = colWord (fun i => r i 0) := by
            change colWord (fun i => r (reflections kf i) 0) = _
            rw [colWord_refl (fun i => r i 0) kf, hcol0]; exact beq_iff_eq.mp heq
          have h1m := col1_mono (hmax (reflections kf) id (dihedral_auto kf).2 (isAuto_id 16 g16Mask)) h0eq
          change colWord (fun i => r (reflections kf i) 1) ≤ _ at h1m
          rwa [colWord_refl (fun i => r i 1) kf] at h1m
    rw [hok1] at hm2
    simpa using hm2
  exact href.run hNo hv1 hvj hv0

private lemma h2_lex_eq (f : Nat → Nat → Bool) :
    ∀ L : List (Nat × Nat),
      OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H2_R1_H4_R1_H3_R2.H2.lex f L = lexCol L f
  | [] => rfl
  | (i, j) :: t => by
    simp only [OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H2_R1_H4_R1_H3_R2.H2.lex, lexCol, h2_lex_eq f t]

private def V1_170 : Nat := 0x5110011010100000000003100110000000000000001
private def VJ_170 : Nat := 0x5150015051500000000003707370000073700370737
private def IR_170 : Nat := 0x1000000010000000100000001
private def IB_170 : Nat := 0x10000000100000001000000010000
private theorem meta_170 : checkColMeta 170 V1_170 VJ_170 IR_170 IB_170 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_170_0 : (checkPacked V1_170 VJ_170 8 128 255 255 254 IR_170 IB_170 (.mk 0 0 [0x6a0000001322004300670047001700360055003500050053003300032a020042, 0x552490044000000000000430033130022540076005652070055000500530003, 0x6b0000000000001554041300030005524c000000150005322b00000000131500, 0x15522432001473430022184a00000000000045003554240013002215000552, 0x1300035222000022570000220700002206000000000000000000250574, 0x26001655340073006304130023000352326400530033000032450048, 0x2403000000000000150413000300055452000000004300230003523200000000, 0x231200130004002b0000000000443212003400042300])).1 = true := by decide +kernel
private theorem cert_170 : NodeRefuted V1_170 VJ_170 IR_170 IB_170 :=
  (leafNode_ok raw_170_0)

private def V1_204 : Nat := 0x110100000515030701170000000000000000000d000700000001
private def VJ_204 : Nat := 0x111100000515031717170000005500371777000f077f033f177f
private def IR_204 : Nat := 0x100010000000000010001
private def IB_204 : Nat := 0x10001000000000001000100000000
private theorem meta_204 : checkColMeta 204 V1_204 VJ_204 IR_204 IB_204 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_204_0 : (checkPacked V1_204 VJ_204 8 128 255 255 254 0x100030000000000010001 0x10001000000000001000100000000 (.mk 0 0 [0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_204_1 : (checkPacked V1_204 VJ_204 8 128 255 255 254 0x300010000000000010001 0x10001000000020001000100000000 (.mk 0 0 [0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_204_2 : (checkPacked V1_204 VJ_204 8 128 255 255 254 0x100010000000000030001 0x10001000200020001000100000000 (.mk 0 0 [0x55003500430025006373003323001a000a00740054002434001300030044, 0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_204_3 : (checkPacked V1_204 VJ_204 8 128 255 255 254 0x100010000000000010101 0x10001000200020001000100020000 (.mk 0 0 [0x67007532646273000000723274002f430010001b2200031a000c001900140013, 0x622f00003200000000000000000000253472230024004500351500056500, 0x68586232000774006f6344000422000000000000002473006332727c00003274, 0x646232006f6300000072320000320000000000000000053423002472006900, 0x75002500650055450015722433057b00680077000774, 0x7232000025])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_204_4 : (checkPacked V1_204 VJ_204 8 128 255 255 254 0x100010000000002010001 0x10001000200020001000100020100 (.mk 0 0 [0x2500157264340024730063233262220c00380843001b00130003, 0x7e62324e000000620022020023005800000000000023022c62324e00000000, 0x250015000572643400247323006300330000000024730063230200000270, 0x3200000000000000006434002473006323723200026200755800000000000000, 0x3400247300632300330000000000001564330023247300630200706200006240, 0x7300630223622200000000007300632372020000000000000000051500757264, 0x2500157264340024730063233262220c003808000000000000, 0x330000000000236232000222002548000000000000230200727c62325e000000, 0x2473006323720000000024730063230200000270002e62325e000000002202, 0x24730063623200022223480000000000000000002500156434, 0x24730063230033000000000015346300640024230200000570620000024032, 0x236222000000000063237202000000000000000005150025726434])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_204_5 : (checkPacked V1_204 VJ_204 8 128 255 255 254 0x100010000000000010801 0x10001000200020001000102020100 (.mk 0 0 [0x45000000000000000035002524733300230063006600387262321e5744001422, 0x2300347200660016003855003532623b000000000000002472633300236232, 0x7262321e00006200000000000000000000000036002606250005152473006333, 0x66003032720000000000000000002574633423002400350028007600660038, 0x63623200000000000000003500250005550065746334002423007300280076, 0x322f000000000000000035002524733300230063006600387262321e47000000, 0x573640063337232240023250035623b00000000000064337262, 0x64525746334230024003500280076006600387262321e0000000000, 0x23002400337263006600160056006562326b0000007262304600000000000000, 0x3200006226000000000024637232000000000000000000003500051500257434, 0x250005150035730063640633720023003462])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_204_6 : (checkPacked V1_204 VJ_204 8 128 255 255 254 0x100010000000004010001 0x10001000200020001000102020900 (.mk 0 0 [0x320022003323690066170015007e00637300706200401000030204000b000a, 0x4032000000000000000024724327002b00637300332332002200002200000000, 0x7500637324003400000000000000002473006362432600061600360033230800, 0x6f1f574400000000000000740064006373220033236200000000007200622300, 0x23026238003f32470000000000007300632200230200726200760075794d00, 0x7375007000656b003f32000000000073006302622200000062020024000000, 0x730063026222000002002400630000000000240033630002006472, 0x1d003f00353b0000320022800076795600003200000000006302623234003f, 0x7700000000002362020072000000000000230200726232004600262500000240, 0x2723432630064003f7b0000000000623200220200747b006f1f0000002202, 0x3f325700000000000072000262233200260025295d006f1f47000000000000, 0x656b003f320000000000000573006302622200000200240000000023026238, 0x6222000002002400630000000000240033630002006472007b00760025750070, 0x343b00000063623000262946000032000000220234003f000000000073006302, 0x346b001832070000000262270000006200020023000000000023020072623200, 0x222500353b00000032022f2c0000000000000000642400633372620002002300, 0x236202003332000000000000000000330023723200022462])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_204_7 : (checkPacked V1_204 VJ_204 8 128 255 255 254 0x100010000000000010009 0x10001000200020001000106020900 (.mk 0 0 [0x622473006323322600002314002e2a007e7a0040104300130003, 0x7429005300000000000064733300236222002419000000000063320022236276, 0x1400000062320022000022000000243200220000000000242372006232002200, 0x242a49000000006362320022590000227e4e00002253000033002300450053, 0x72002e7a59000072006200000000000064733300236222340000000032002223, 0x22230000228000757b00000023321e0000620022252b5c000000000023622200, 0x3300236200000000632332000000000064003373006362220072000000623200, 0x3300720000000000006473006362232234000000000000003500250005156473, 0x3600630026000605007300550025140000000000001564247300632300, 0x633200222362760000000000002473006323623226002e2a007e7a004010, 0x35002523637200622432002200333e007d0015002d0000221c000000, 0x73006300747a590000620022490000622e5e0000006232002200002200000000, 0x2a49000000236200720000000023622234000032000000000062320022006764, 0x233200221e00000062320022757b4c00000000230062320022007e002e, 0x632332000062000000333200000024006300623200222300002230000033252b, 0x647300636222184523340000000000000025000515340024, 0x33])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_204_8 : (checkPacked V1_204 VJ_204 8 128 255 255 254 0x100050000000000010001 0x10001000200020001000106020908 (.mk 0 0 [0x3f1600381800000000026400247300636f000063003368007e4962324e140a, 0x23006300000063723800000000632372000200000023020000000063230228, 0x7558000000000000630200230000720002390070002e2c000000000024733302, 0x237062000062403200000000000000006434002473006323723200026200, 0x4505007500157300636472070000236600000000000064330023247300632a02, 0x726800002300722f000000000000000000000000360026166533240023250035, 0x6362000000000073006323720200000000000074006434002463237200330000, 0x156332743400240022230000227544450036060000000000220200237300, 0x5600055515643473006323320022746224000000000064736222007200000000, 0x640005007f007e7c00370076790077471c0000000000000000000000000027, 0x15000572006263340024320022230000000000000063236200723200220033, 0x3200220044740500300000232d24000000000000150005647362220000000000, 0x257464730063236232002234000000000000000015647300632362, 0x35052300257200622463320022003344744500002200000000, 0x23720062253200337400220500003200000000000073006323326224002200, 0x2462002253000022700814000000320000230032006362006f6c0000000000, 0x6473620063000033002300000000000033622400231d00272a00302b320000, 0x4023100053000000000000230022622a002606006669006300530040000000, 0x62006400151700650027007600442600363573006324002532, 0x322300000000000000440034330062227a007768730063000000540044730063, 0x7574621500056400450077004435170027002573006324, 0x443332002200346200647300630000000022002462006473006300, 0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_204_9 : (checkPacked V1_204 VJ_204 8 128 255 255 254 0x80100010000000000010001 0x10001000200060001000106020908 (.mk 0 0 [0x3f006e32003e0000000000006472322473001300030022007d4b0028633358, 0x330000000062320022027d4d00000000000000230013000372006202007a006f, 0x64320022247323001300030d020000000000247262000232150000626e003e63, 0x643200222473230013620000236500002203000000000000000025746200, 0x320022240003230215002d0000620002000000320022020000320000000000, 0x633300130003230d000000000000002372623263220000000024631300030000, 0x6200450037740064330000022f23000000000000000000257400647332002224, 0x7263331300030000000002460055630000000000000000257324633200220055, 0x240200])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_204_10 : (checkPacked V1_204 VJ_204 8 128 255 255 254 0x40100010000000000010001 0x10001080200060001000106020908 (.mk 0 0 [0x732362000335240013002900272a3200150000623b006e003e336319002d5d, 0x6200220024630064003f0f000022000062000000036200340013000000000000, 0x7333001300030072006f630819000000340024720062002200730000000034, 0x3500000000000000640023327300130003720062002200757b2c1e6333000000, 0x320022625600360017002300380066066f000000007200626400552400150003, 0x6200233200226e00000000007400643224720062002213000000000013000300, 0x2200000000620023252432000000000362220024150000006232002260000000, 0x564242276790000000000152300242a630000001500130074730000, 0x22002362800000000062320022000000242200237a00002280007f003f7c0f00, 0x75006500450035002515000564242217000000000000001500056424730063, 0x7500650045003500251500056424730063622200000072006223320000000000, 0x220000000000000000])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_204_11 : (checkPacked V1_204 VJ_204 8 128 255 255 254 0x100010000000000010201 0x100010c0200060001000106020908 (.mk 0 0 [0x261600060564347300637200020024233f0000002372000238002e5962325e14, 0x720002002300000023020000002302007228006f006818000000000000000000, 0x22200254800000000007200020000006323007239000002700040007e7c0000, 0x200002370620000620002403200000000000000000024237264730063623200, 0x24730063232600006330006600000000000000643400630024236500757b2a, 0x23003362220000000000726323020000002433007200230063000000, 0x233200222473620063000022050017000000233200220034571c4e5545003606, 0x2362320022000000000000000000347362332200235700477424000000000000, 0x22230000000062220023003200300026290027571c00000000000024730063, 0x2234152400000000000015000564736222000000000000157200626334002432, 0x232d0000227f4c7c0000000000000000007500650005746473006323623200, 0x336200233200225424000022000000000000007332002223620063007200, 0x32006362006f6c1c0000225545000062000000000023623200227400720000, 0x3200227f00000000000034246332237e7c000000000000242372320022000023, 0x22000062000000000034637200620073320022230000232d24000000002423, 0x66005617007762740072000062652400000000000024633223720062002200, 0x220054])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_204_12 : (checkPacked V1_204 VJ_204 8 128 255 255 254 0x100090000000000010003 0x100010c0200060001000106020b08 (.mk 0 0 [0x2300000000002200337300130003002400393a00403b060000221646475719, 0x7848000000000000006332002223530013000300626674006400000000636222, 0x777e22580000000000005300332300130003320022003e006800076c00383c00, 0x2d000032272b00000000000000002413007300036300536233740064007c00, 0x7400643224000000000000000074730013000363005300642433623225004f2a, 0x24007300036300640053623322000000222300000000000000230013, 0x3200340029003e3700000000001300037200620532270000322d2a0000006362, 0x355004500350023250034320000000000530013006273007400640003330023, 0x6362220000006223003632570000320000000000000000647362006353001300, 0x730063622200000000002472006223001d002700262a32000000007300, 0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_204_13 : (checkPacked V1_204 VJ_204 8 128 255 255 254 0x100010000000000010003 0x100010c02000e0001000106020b08 (.mk 0 0 [0x76790074733300002400000000003200150022290066066900373423541953, 0x220024623505002500152b7a2a4b004010002e5e000000000000001562007264, 0x6323320022000000002200140073756400656200000000000000000023, 0x6332237200620022007e007d00252b00787c4b000000232200327000, 0x626700777a4f006d640040100000000000227400737562006500003272000000, 0x623300231500000023622e0000222d2a00700000000000000063233200220033, 0x6374340000220000000000002473320022236200630000221400000000001473, 0x3200226400000000240014233200226300002270000000000000221473000500, 0x6222003200250037342300240000733300002270080000000000002473001423, 0x226e0000626f6333581900000000622369006300006240000000000000006463, 0x3200223f000000007323001300030032623e000000006400237200623200, 0x362320022000000003473001300032200244b000023001300030072002248, 0x3200223f0000626f633347000000000000000000002574006424001573230013, 0x1300030072320022003e00774f0000000023001300037200623200226e0000, 0x2270003d3c0000626f006e63003e330000003200220000000000000024732362, 0x7300130003220024080018002700765600360000007200623200220000, 0x2700472400000000620023242a32003f0f0000002423006200003200220000, 0x605002515743400247200622332000000000000000025647300636222150005, 0x5505007500650035002515642473006362220000000000000000002600551600, 0x160006])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_204_14 : (checkPacked V1_204 VJ_204 8 128 255 255 254 0x100010000000000010001 0x100010c0200060001000106020b0a (.mk 0 0 [0x564600063500150036002655006500250524333272637444001422, 0x320000000000000000052472326333002362007d007374000032000000000000, 0x0])).1 = true := by decide +kernel
private theorem cert_204 : NodeRefuted V1_204 VJ_204 IR_204 IB_204 :=
  (branchNode_ok (R := IR_204) (B := IB_204) (R1 := 0x100030000000000010001) (B1 := 0x10001000000020001000100000000) ⟨4, by decide⟩ ⟨1, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_204_0) (branchNode_ok (R := 0x100010000000000010001) (B := 0x10001000000020001000100000000) (R1 := 0x300010000000000010001) (B1 := 0x10001000200020001000100000000) ⟨5, by decide⟩ ⟨1, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_204_1) (branchNode_ok (R := 0x100010000000000010001) (B := 0x10001000200020001000100000000) (R1 := 0x100010000000000030001) (B1 := 0x10001000200020001000100020000) ⟨1, by decide⟩ ⟨1, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_204_2) (branchNode_ok (R := 0x100010000000000010001) (B := 0x10001000200020001000100020000) (R1 := 0x100010000000000010101) (B1 := 0x10001000200020001000100020100) ⟨0, by decide⟩ ⟨8, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_204_3) (branchNode_ok (R := 0x100010000000000010001) (B := 0x10001000200020001000100020100) (R1 := 0x100010000000002010001) (B1 := 0x10001000200020001000102020100) ⟨1, by decide⟩ ⟨9, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_204_4) (branchNode_ok (R := 0x100010000000000010001) (B := 0x10001000200020001000102020100) (R1 := 0x100010000000000010801) (B1 := 0x10001000200020001000102020900) ⟨0, by decide⟩ ⟨11, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_204_5) (branchNode_ok (R := 0x100010000000000010001) (B := 0x10001000200020001000102020900) (R1 := 0x100010000000004010001) (B1 := 0x10001000200020001000106020900) ⟨1, by decide⟩ ⟨10, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_204_6) (branchNode_ok (R := 0x100010000000000010001) (B := 0x10001000200020001000106020900) (R1 := 0x100010000000000010009) (B1 := 0x10001000200020001000106020908) ⟨0, by decide⟩ ⟨3, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_204_7) (branchNode_ok (R := 0x100010000000000010001) (B := 0x10001000200020001000106020908) (R1 := 0x100050000000000010001) (B1 := 0x10001000200060001000106020908) ⟨4, by decide⟩ ⟨2, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_204_8) (branchNode_ok (R := 0x100010000000000010001) (B := 0x10001000200060001000106020908) (R1 := 0x80100010000000000010001) (B1 := 0x10001080200060001000106020908) ⟨5, by decide⟩ ⟨11, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_204_9) (branchNode_ok (R := 0x100010000000000010001) (B := 0x10001080200060001000106020908) (R1 := 0x40100010000000000010001) (B1 := 0x100010c0200060001000106020908) ⟨5, by decide⟩ ⟨10, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_204_10) (branchNode_ok (R := 0x100010000000000010001) (B := 0x100010c0200060001000106020908) (R1 := 0x100010000000000010201) (B1 := 0x100010c0200060001000106020b08) ⟨0, by decide⟩ ⟨9, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_204_11) (branchNode_ok (R := 0x100010000000000010001) (B := 0x100010c0200060001000106020b08) (R1 := 0x100010000000000010003) (B1 := 0x100010c0200060001000106020b0a) ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide +kernel) (by decide +kernel) (branchNode_ok (R := 0x100010000000000010003) (B := 0x100010c0200060001000106020b08) (R1 := 0x100090000000000010003) (B1 := 0x100010c02000e0001000106020b08) ⟨4, by decide⟩ ⟨3, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_204_12) (leafNode_ok raw_204_13)) (leafNode_ok raw_204_14))))))))))))))

private def V1_210 : Nat := 0x5110100110537035717770000000000000000001f375705151101
private def VJ_210 : Nat := 0x5111500110537035717770000035705371f7f001f377f077f3f7f
private def IR_210 : Nat := 0x1000000000001000000010001
private def IB_210 : Nat := 0x10000000100010000000100000000
private theorem meta_210 : checkColMeta 210 V1_210 VJ_210 IR_210 IB_210 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_210_0 : (checkPacked V1_210 VJ_210 8 128 255 255 254 0x1000000000201000000030009 0x10000000100010000000100000000 (.mk 0 0 [0x36002644000645545215000500650035421300004223000042630000427e7c17, 0x255444135200230003000042000000000000000000])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_210_1 : (checkPacked V1_210 VJ_210 8 128 255 255 254 0x10000000000010000000b0009 0x10000000100010200000100000000 (.mk 0 0 [0x540053150005520037164217440026130000004213650000427e007f33, 0x5342004300004263004c00474e7b25000000001542052e002f000000000000, 0x43030013000013000342004c4f000000000005])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_210_2 : (checkPacked V1_210 VJ_210 8 128 255 255 254 0x1000000000101000000030009 0x10000000100010200000100080000 (.mk 0 0 [0x65544050015002452422375000000524280077b1a007e3e0000422d002e2a63, 0x5473002343520053000300744200442429002600173700270000000000000000, 0x64030073520054420044240000000000000000000000004515056400, 0x25000500640352444d00002300000000005242005303070800100000420000, 0x5000000000000000054035300430048004f007a003f4e2c0046420000000045, 0x27007600266524002579290075736c68002010000000000000524203001524, 0x1300032300330015501800000000000000000000005452030013434200440064, 0x5200000000000005420024001300034315007573640000000000350500255300, 0x73531342004333000300237700000000002500152473230033001600130006, 0x24735300130003230033430042002629002800580065007d747c0000000000, 0x245342230052062a79007774006473007600004200000000000000, 0x4223150035730013007a79242c00272a00640000000000, 0x4400642542030013000d00333d240027737c007a2a00004235002e002d2c1f, 0x52000342232979007e7a64000042000000004200000000000000430052, 0x793300000042000000000000002300130352420000235500575e002e002d2400, 0x550005130023250015744200275400520044243500000000004442241300237e, 0x1600000042000000422300130024007b003725002e002d2a0000000000000000, 0x150054245300520044070077421300272a00000025050015005223, 0x1343004452005300750057077442270000137e3e0000422d002e2a00000000, 0x530052421d37150000524800464d000000000000000000150005730003004554, 0x440043030013002423420045000529280000000000240043230013, 0x5300520013732400030000000000134203430000000000000013000373244342, 0x1300362500230045434200000045002500230005030013444d00000000000054, 0x75730053004313000352424500152400000000000000520003, 0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_210_3 : (checkPacked V1_210 VJ_210 8 128 255 255 254 0x1000000000001000000030009 0x10000000100010300000100080000 (.mk 0 0 [0x24427f0000000000000044005253002400640043427a00767900732c1f002f23, 0x1a000000000024530043002500644200737c001a0f0000000064004300540044, 0x544352004424427c2c004800670800177a002e00000053420043005210, 0x53434200520044000000005242000000000000])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_210_4 : (checkPacked V1_210 VJ_210 8 128 255 255 254 0x201000000000001000000030001 0x10000000100010000000100000008 (.mk 0 0 [0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_210_5 : (checkPacked V1_210 VJ_210 8 128 255 255 254 0x101000000000001000000030001 0x10200000100010000000100000008 (.mk 0 0 [0x540044150005520074734200432500004230172b0a002e6e0000427d007e7a33, 0x1505345323001300245242005474790076000767007700000000000000001645, 0x42000000000000007413002373524200542400000000000000000000000035, 0x545d000000007353420043000000000054004453005242004313000718002000, 0x574150000000000000000530043135500750500655242000000250015003413, 0x340077007674007535790026290025233c3800102000000000000052421300, 0x1675006500030006520800000000000000000000000044530043130003524224, 0x5500000000000000053001343000342150500250044233400000073006300, 0x130003544200354325004428242c0048000023000327000000355300030063, 0x430042167a290027242300260000000000000000000063005323, 0x7c0f00000000000000000052420053050065230003002a29747c00777a003400, 0x5440034530043030013524200545d740077232c002a7a00004265007e007d, 0x4300230052134200637929002e2a3400004200000000420000000000000000, 0x734352005323000313420063000518007e00474e007d740044000000, 0x7300532e29630000000052420000000000000000734352005323000342000000, 0x7e007d7a00000000001500054424000300520054746500000000005242240300, 0x4352420300777a007306000000420000004273005300030074002b00677500, 0x45000300460026662452770000032e6e0000427d007e7a0000000000000044, 0x4300230013035b67050000035800565d00000000000000430044005316130023, 0x5323000000000000000043231352000600377466001642000000000074447300, 0x750025434500730015130003545d0000000000744400230300000000002413, 0x3500057400000000000000002300135203006600467500730055534200000000, 0x454453004300230352422400])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_210_6 : (checkPacked V1_210 VJ_210 8 128 255 255 254 0x1000000000001000000030001 0x10300000100010000000100000008 (.mk 0 0 [0x7452005424422f0000000000002452005300430026422a00232c0f007f73, 0x52200a000000000000000544005253004300540075244200232c000a1f000000, 0x8004800371800072a007e0000000000000000350025150005442453422300, 0x42005200540000004200000000000000442442230034000567])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_210_7 : (checkPacked V1_210 VJ_210 8 128 255 255 254 0x1000000000101000000010001 0x10000000100010000000100020000 (.mk 0 0 [0x44730053522322002d24720062007e021b001e3e041a000a0019003400140063, 0x2874006400002200027e2c170000000073005323130c000000000000000000, 0x52220002420043000000000000006200520042020013000300721d000d227b, 0x23000215000000000000527200620042007e007522001d00282c7b0000000062, 0x52004202000000430052420044003377007e00570023222c7c000c13070000, 0x2322020000000003620072220000720062000000000062005242030023020000, 0x42007e22150000000000435200420015050033001773000000000000005342, 0x42006200720052002600772322740064001f0075000000000000235245720062, 0x53])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_210_8 : (checkPacked V1_210 VJ_210 8 128 255 255 254 0x201000000000001000000010001 0x10000000100010100000100020000 (.mk 0 0 [0x540065005545001d002f007e007d00252b7c0f0713006302000c006b000b000a, 0x4403252b0000000003620022007200425200537d7c0000000000007200425200, 0x42002200620052006606007b005b197a3000000000004362007200524200, 0x30073000805007500237b000000036200520042380000424800781820000000, 0x52004200530500750014032200237b00476d000e000022000000000000422224, 0x2200000000004243004405007424001400000000236200520072220000000000, 0x7d00277b0000000000422200232b0029000e06000d0000007300230003220000, 0x420000000000000000245253430042030014220023007200792900262a00, 0x4372005215220000000000002300527200620042737c00580048220008003700, 0x24005300432372005200000023005300])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_210_9 : (checkPacked V1_210 VJ_210 8 128 255 255 254 0x401000000000001000000010401 0x10200000100010100000100020000 (.mk 0 0 [0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_210_10 : (checkPacked V1_210 VJ_210 8 128 255 255 254 0x401000000000001000000010801 0x10200000100010100000100020400 (.mk 0 0 [0x4205])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_210_11 : (checkPacked V1_210 VJ_210 8 128 255 255 254 0x401000000000001000000010201 0x10200000100010100000100020c00 (.mk 0 0 [0x7000000000000000000000015744414132400255300234372220e001a320002, 0x432372005222000000000000000025000514530023720015744322, 0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_210_12 : (checkPacked V1_210 VJ_210 8 128 255 255 254 0x401000000000001000002010001 0x10200000100010100000100020e00 (.mk 0 0 [0x3224370015057472070000000042000355004500350600750005622234003a, 0x13530023430054420032247200000000000000000000005343135242, 0x2000000000000025200540442270007004700252b002d241700000000, 0x53420043003e002d24000042000200432f003f00571f0030220000024703041e, 0x7e7c0200000000000000545342004362007200520000000000447252000200, 0x420000220000000000007222440042680056006252005a6d000000520042227d, 0x4352420053004500250077747200622422000000000073435200420053230000, 0x7500257b2b0000000000000000000000002700463600267500650055544400, 0x23000324720062007e0067002d])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_210_13 : (checkPacked V1_210 VJ_210 8 128 255 255 254 0x401000000000001000000010001 0x10200000100010100000102020e00 (.mk 0 0 [0x620052302b000000000000007300436203007200520042220029004826141c37, 0x747b0400000000000322250023004705001517000000005342004303007200, 0x74007672007724000000000000000062005200422203082600060025140075, 0x3004247050017003300620700760015000022000000004200220043230013, 0x2200252800180007004853005400430047002f002e231e080400000000, 0xe002f0007002e230000007200520042227e0013140300000052004200534300, 0x6200745300547900382b24000042000022000000002242006200545300480043, 0x43521372006222730005002e23002d7a000000000000005222004200, 0x52300000000000022002400292b0038660076002600747a2a331e0000000000, 0x72006200742b16241d00000000000000000043622200524200444b00472a0057, 0x23004222030062800000000043720062004222757b00000000000075, 0x7400252b130000220000000000520042005300767200627a00585510007e33, 0x6273000300000000000000532372005200224200624400030043450030002f, 0x42002200247c16007d0000000000000026000616557323220000000023420043, 0x242b7a140f0000220000000033222300030052000000000053004323130003, 0x44524322747224000000000000005372005200220073420043230013, 0x247a000000000000430023420052004424227300761f14002f00000000, 0x720052004222])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_210_14 : (checkPacked V1_210 VJ_210 8 128 255 255 254 0x1000000000001000000010101 0x10600000100010100000100020000 (.mk 0 0 [0x420013070077000f00352c0028000c001b6506000042167b34003a1a00190014, 0x324001606740000000000240005740064030400731e007d00000000000000, 0x520042005323])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_210_15 : (checkPacked V1_210 VJ_210 8 128 255 255 254 0x1000000000809000000050001 0x10600000100010100000100020100 (.mk 0 0 [0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_210_16 : (checkPacked V1_210 VJ_210 8 128 255 255 254 0x1000000000801000000050401 0x10600000100010108000100020100 (.mk 0 0 [0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_210_17 : (checkPacked V1_210 VJ_210 8 128 255 255 254 0x1000000000801000002050001 0x10600000100010108000100020500 (.mk 0 0 [0x722c0057290000024700302203000000000000002202007323002d2c7b2417, 0x42020000000000244300725200420053020000000000054300420025004d7b46, 0x4200430052007423002a7a007679620000000043420200000062005200, 0x227c000000000053420043230022721e0000422f002e2c000022757b680000, 0x7700670078005800483800000000434200440073230022000023000022000042, 0x250045001500760036350074007328002f002e2c000000000000432200235253, 0x7400732300000000000000520042224300446479007600740073230000000042, 0x434500])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_210_18 : (checkPacked V1_210 VJ_210 8 128 255 255 254 0x1000000000801000000050001 0x10600000100010108000102020500 (.mk 0 0 [0x30002d2b070602000000000000004303004224220023004d002d7b2b1d007d3d, 0x520023000000520043004250000000004303005272004200730062257b2200, 0x22005542000000624200524500000043230072004200000023000372006200, 0x5200420053006200030072222c04070000000000007343005323000352, 0x434200440324640005720062220000000000000053245200437200422200, 0x140a0600000000000000004202007274220306007f7c757b3e17000000000000, 0x53002352430003007200422229006600560046020000024700800057, 0x2030023005443004424220000000000000053520054244272220000, 0x4342536200520014040072220305007c7f000022802a0000, 0x250005144472006200734300420400642300030024545200531500, 0x22430042520053007f000022037c001000560200000000000000, 0x422200470058230003040000000000002200160206150003002c00252b0037, 0x600257402007229002800570047002622000000000000000054720044735243, 0x730023000302222c37007f7c00000000437200422215140a0000000000000042, 0x7600360000027e7c002f22000022000022000042000000000000520042005424, 0x5200000000725200420200000000000062005203430200720023007924, 0x65002f0500252b7c7a000000006200520042004500280067002523002622150f, 0x22002d00252b0080007d00757b10000022000000000072006200420000222a00, 0x820007e007d7c2b402900262203000000000000004300522372004200620073, 0x52007200420000000000000000000443620042530052004800180047500079, 0x555e007f0078720000227d68007e7a00000000430052006200420000004362, 0x252b0000007322000022000000000000440400534352004200676600760057, 0x5200535e00000023720062004267007f73000000001404237d000d002f, 0x524372006200421404007400752322000000520042005322, 0x5200720042220023])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_210_19 : (checkPacked V1_210 VJ_210 8 128 255 255 254 0x1000000000801000000010001 0x10600000100010100000100060100 (.mk 0 0 [0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_210_20 : (checkPacked V1_210 VJ_210 8 128 255 255 254 0x1000000000001000002010001 0x10600000100010900000100020100 (.mk 0 0 [0x22])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_210_21 : (checkPacked V1_210 VJ_210 8 128 255 255 254 0x1000000000001000000010801 0x10600000100010900000102020100 (.mk 0 0 [0x573])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_210_22 : (checkPacked V1_210 VJ_210 8 128 255 255 254 0x3000000000001000000010001 0x10600000100010900000102020900 (.mk 0 0 [0x2300422200522a00480000000054004244002223730058007e7c001808630034, 0x5322420052004323000300000000000000055443520042002223030000004300, 0x530042221d00371b000000000054004244730022005300432300030000000000, 0x52001300372300337c006f3f002f00582c7a790814023a0000730000007300, 0x43000000001303220000000000432300130052004200000000002242004303, 0x25051e130000220000002200137a0015007d7c00000000050025530022230042, 0x24044200430300733700360057071654003375006500552200, 0x2300540052600075006f080018007d061500000043004222807b0000000000, 0x1508000000000000000000730043002342530003241722740000000000220033, 0x73005322232400157a000000000000007300547422170700160035, 0x42004323000322021e7b0000000044007300433300235200420053000500, 0x150000000000000005420015545300232273007f000042030080007514000000, 0x2500050073225300520000000000534200432a00352437000000430042228002, 0x240473420043002300035322020000420000000000240026004500543500, 0x5322000000000000])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_210_23 : (checkPacked V1_210 VJ_210 8 128 255 255 254 0x5000000000001000000010009 0x10602000100010900000102020900 (.mk 0 0 [0x540300000000004535002500052244580000004200225200532f0000222e2308, 0x220000000022004347003700487200000000004535002500055243004407, 0x22004372005256007600730060005019000000437200520042370000423d1d3b, 0x5323000000524300420000420000000000520022420043280048000000004200, 0x25001543002200520044170037037200732c5400])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_210_24 : (checkPacked V1_210 VJ_210 8 128 255 255 254 0x1000000000001000004010009 0x10606000100010900000102020900 (.mk 0 0 [0x52230042220500757b00767a00580048000700000000730042005323221d0037, 0x442472730053])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_210_25 : (checkPacked V1_210 VJ_210 8 128 255 255 254 0x1000000000001000000010089 0x10606000100010900000106020900 (.mk 0 0 [0x2200130052560054720015000000000000537252004222231c007700173733, 0x524300230013720042000573227420004800580064001f007e001e0035000000, 0x231400000000000043720042142200242b000000000000000000004525440024, 0x43004454007372001800170705007c00757b2c130000222e000000422200442f, 0x4400423700000000437200524200220000000000000000000035002552001522, 0x5400430000000045350025000552481700000052004200431718000000430052, 0x25000573005200220000000000225200656e3e005e00074453000052, 0x530043720052002242004728004800454e00262a1c0000004200225200533d, 0x757b2c00000000000000445372005273432200420f00004200220000000000, 0x13722c00424600792a00180000000000000000430300522200737205007c, 0x1372004200000000130372005200420000000000530052724303001300, 0x52004272007300444300220023004e002e6d007d00287c2c161e, 0x2275005564530054722400237b0000000052004200534372252b160000, 0x225300542403003000237b2b0000000000735243230003007200420000000000, 0x2200000042000000000000000000002544725215000564430042])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_210_26 : (checkPacked V1_210 VJ_210 8 128 255 255 254 0x1000000000001000000010009 0x10606000100010900000106020980 (.mk 0 0 [0x4372004224227a2a1e1600000000230022001300282c7a331d, 0x42002200035c5814000000000000535243720042220000000000757200742b24, 0x42222b0026001c003d00000000231300034200225600002215000000230013, 0x34253003323005200227c0078726e3a00000000003300231300030052, 0x28007f001e006d5500757b007c100000005342002200230003807200000000, 0x7e007d0d000000000000000033230003001300522200420025290048780038, 0x7b222c0000520300000000035200422200000000000000230013220352005a5e, 0x72005200422200000000000000000000150554004423520053437200420075, 0x260074222b2415000000000000440043457200427a005800480007221c0000, 0x2c33000000000000000000530003007200234352003313760066005600540042, 0x7372004200747b0028222a371e16000000000000004200722274160500640075, 0x7b22000000034225002d000042302b0000000000000000000024005352430300, 0x734352004200532300030072000000000000005224437200420075, 0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_210_27 : (checkPacked V1_210 VJ_210 8 128 255 255 254 0x1000000000001000004010001 0x10602000100010900000102020908 (.mk 0 0 [0x430000002400530043230e008000300078002672005222000d0007])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_210_28 : (checkPacked V1_210 VJ_210 8 128 255 255 254 0x1000000000009000000010001 0x10602000100010900000106020908 (.mk 0 0 [0x53137200520014430063002f001500000000530043237200521c0722030a0033, 0x53001300440023437400247b0066005e2b00690068004e6c0e00050000000000, 0x63002300000000002300140053004300137400247200000000000000735200, 0x5423007200447300530000000000004473005300432372221800000000134205, 0x55002500150500])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_210_29 : (checkPacked V1_210 VJ_210 8 128 255 255 254 0x1000000000005000000010001 0x10602000100010908000106020908 (.mk 0 0 [0x222372171400000000000000005342227b0076007579004823741c00773702, 0x2300130008002700062400000000000072225200535f0078007f007e7c000000, 0x14007e0000000042232200000000000042230072222973141e00000000004222, 0x420000000000534200430022722a0000720052004210002e0000422d2c13, 0x132252005a00585c0005190674005400166400000000220000222300807372, 0x43720052220816004200000000247300432215000000000000000000005323, 0x43720052220000000073])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_210_30 : (checkPacked V1_210 VJ_210 8 128 255 255 254 0x10000000000010000000d0001 0x1060200010001090c000106020908 (.mk 0 0 [0x1525447200452443004257000000000015000574005453720052002247021703, 0x522d240000000000740054534200220052247f720000000000000000350500, 0x350525001543004400000000420022006700766600742b000827003000, 0x2500150005536700542200000000000000055400445352430025740000, 0x351552445342003200430025450016060074242b000800300057004772220000, 0x790000227d3b0000428000303d002d7224690200000000000000000000000000, 0x5006500742b000052004200220000000000000044425343005200226000752c, 0x303d002d007579006700762472000000000000000000434200220044660006, 0x445343323d0057005237002d0030722422000000000000000052220042005460, 0x5700000000050025740072002423002200264717000000000000000000000500, 0x2372005200224200780f007f007e7c2c3b0000007400727300760026, 0x53000042000000000000004424730043530023420052220a0080002d00070076, 0x4322002300520046006573420044100000005200224200430000004200225200, 0x43230052004210063b0000000000000044534222002300787c2c0000000000, 0x7300152f2c0000002200000000004200227223002a7c00252b007e007d7a0000, 0x73435200420053230072222436000000000000004452004243002605720075, 0x445200424372002273002324002900787c0e000000000000, 0x72520000225a7b00585e00000024237e0080007d74007f7c0000420044002867, 0x72004222000000230052002272000042000000000000007300534322002300, 0x732b240000422e2c0000000000004352004200532300262200252b1000000043, 0x422200000043007200520000000000434200227200740023])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_210_31 : (checkPacked V1_210 VJ_210 8 128 255 255 254 0x1000000000001000000050001 0x1060200010001090c0001060a0908 (.mk 0 0 [0x30072426400002255000053450005740000007200742b070000032d3b240215, 0x4500057422000000000000000054444352720042220000000000435200222300, 0x500007200520042000000000000004372520042030027000700760026005500, 0x53420032004300520027680055007800370026002d7222033e24170a000700, 0x72005222000000000000000000524200327300537223220000000000, 0x20042004b4f002f002e00282c0b1e0000000000530023437200522200020e16, 0x3422f0200000000530043420064037e7c2c0000000000007200237300522200, 0x27240023000000002300030052005464220000532a004e00283b0000000053, 0x753b240000002200000000033222000000000000435200420053730003220072, 0x56007d002d74000000000000000000735243230003227c007800060025722b00, 0x42220003007e00])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_210_32 : (checkPacked V1_210 VJ_210 8 128 255 255 254 0x101000000000001000000890001 0x1060200010001090c000106060908 (.mk 0 0 [0x520042000000000052220042000500744473006300437a080000222f0323023a, 0x35447342006300430000000000435222006300530042727d0000004300227200, 0x520042247200266700475700770075746d687300000000000046160065000600, 0x444553522443004200251600767200757400636e0000000000000000005343, 0x22004515240005006300000052227600807500000000000000000000001522, 0x544342004400630022520053000524002629007757380000000042, 0x4543280000222f0000000000000000001500054453435200427424722e000000, 0x420000000044430042460000000000220042005444003572006500, 0x15037200524400437300800030002f2322000b0a])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_210_33 : (checkPacked V1_210 VJ_210 8 128 255 255 254 0x101000000000001000000090001 0x1060200010001090c000106860908 (.mk 0 0 [0x440063001522240026660065730006002500500068002f001f231d0b08023a, 0x2423037200520042227d3d000000000000000000000054534342, 0x3520042224400434745052e00000000004303004200520046002606242f23, 0x6300535200430300254400422200242768000000000000000053, 0x2252564a570000720052004277007e7a0000000053004352224800586e000052, 0x50065007372006300747b070300007200520042000000000000004303004200, 0x22434200442400262a0000420044002700051f1d000000000000534200220043, 0x42440043450025002622002700752437007f7300000042002200000000005200, 0x1d002d0300000000000000005453434200440072222400000000000000535200, 0x222e0000000000732342225800000000235222486e0000000000005343420044, 0x220353235200540000720052004277007e007d7a00000043007200520042, 0x45434800000000004200240022720300730063062f23000072005200000000, 0x44007e007d7a0030002d280000000000000072000344220024006352005325, 0x4200432453005206002500160000420000000000004303520022005400247442, 0x4200000000000000534243240500150300792a001f003e000000000000440063, 0x53242300432203002e00350000000023720052220e0a00000000430072005200, 0x52442300434522000000000072005200])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_210_34 : (checkPacked V1_210 VJ_210 8 128 255 255 254 0x1000000000001000000090001 0x1070200010001090c000106060908 (.mk 0 0 [0x44242f0800000000000000000054445372005200734200432300242b7a0f02, 0x72005222004224737a2a1800000000000005540072520042007443, 0x5272001500450055060076003605007500742a002d2400000000247a2a0e0000, 0x7222000000000054004443002352004222007200740000000000004342002200, 0x22380000000000000000005400244453420022237229002f73007d0000002300, 0x73004372230030002f2200000000002372005243])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_210_35 : (checkPacked V1_210 VJ_210 8 128 255 255 254 0x1000000000001000000010001 0x1060200010001090c0001060e0908 (.mk 0 0 [0x2325243800800030740000000000000000447353004323740025722405003f22, 0x23440043730063005500457200520000000000006300534372005200, 0x0])).1 = true := by decide +kernel
private theorem cert_210 : NodeRefuted V1_210 VJ_210 IR_210 IB_210 :=
  (branchNode_ok (R := IR_210) (B := IB_210) (R1 := 0x1000000000001000000030001) (B1 := 0x10000000100010000000100020000) ⟨1, by decide⟩ ⟨1, by decide⟩ (by decide +kernel) (by decide +kernel) (branchNode_ok (R := 0x1000000000001000000030001) (B := 0x10000000100010000000100000000) (R1 := 0x1000000000001000000030009) (B1 := 0x10000000100010000000100000008) ⟨0, by decide⟩ ⟨3, by decide⟩ (by decide +kernel) (by decide +kernel) (branchNode_ok (R := 0x1000000000001000000030009) (B := 0x10000000100010000000100000000) (R1 := 0x1000000000201000000030009) (B1 := 0x10000000100010200000100000000) ⟨3, by decide⟩ ⟨9, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_210_0) (branchNode_ok (R := 0x1000000000001000000030009) (B := 0x10000000100010200000100000000) (R1 := 0x10000000000010000000b0009) (B1 := 0x10000000100010200000100080000) ⟨1, by decide⟩ ⟨3, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_210_1) (branchNode_ok (R := 0x1000000000001000000030009) (B := 0x10000000100010200000100080000) (R1 := 0x1000000000101000000030009) (B1 := 0x10000000100010300000100080000) ⟨3, by decide⟩ ⟨8, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_210_2) (leafNode_ok raw_210_3)))) (branchNode_ok (R := 0x1000000000001000000030001) (B := 0x10000000100010000000100000008) (R1 := 0x201000000000001000000030001) (B1 := 0x10200000100010000000100000008) ⟨6, by decide⟩ ⟨9, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_210_4) (branchNode_ok (R := 0x1000000000001000000030001) (B := 0x10200000100010000000100000008) (R1 := 0x101000000000001000000030001) (B1 := 0x10300000100010000000100000008) ⟨6, by decide⟩ ⟨8, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_210_5) (leafNode_ok raw_210_6)))) (branchNode_ok (R := 0x1000000000001000000010001) (B := 0x10000000100010000000100020000) (R1 := 0x1000000000101000000010001) (B1 := 0x10000000100010100000100020000) ⟨3, by decide⟩ ⟨8, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_210_7) (branchNode_ok (R := 0x1000000000001000000010001) (B := 0x10000000100010100000100020000) (R1 := 0x201000000000001000000010001) (B1 := 0x10200000100010100000100020000) ⟨6, by decide⟩ ⟨9, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_210_8) (branchNode_ok (R := 0x1000000000001000000010001) (B := 0x10200000100010100000100020000) (R1 := 0x401000000000001000000010001) (B1 := 0x10600000100010100000100020000) ⟨6, by decide⟩ ⟨10, by decide⟩ (by decide +kernel) (by decide +kernel) (branchNode_ok (R := 0x401000000000001000000010001) (B := 0x10200000100010100000100020000) (R1 := 0x401000000000001000000010401) (B1 := 0x10200000100010100000100020400) ⟨0, by decide⟩ ⟨10, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_210_9) (branchNode_ok (R := 0x401000000000001000000010001) (B := 0x10200000100010100000100020400) (R1 := 0x401000000000001000000010801) (B1 := 0x10200000100010100000100020c00) ⟨0, by decide⟩ ⟨11, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_210_10) (branchNode_ok (R := 0x401000000000001000000010001) (B := 0x10200000100010100000100020c00) (R1 := 0x401000000000001000000010201) (B1 := 0x10200000100010100000100020e00) ⟨0, by decide⟩ ⟨9, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_210_11) (branchNode_ok (R := 0x401000000000001000000010001) (B := 0x10200000100010100000100020e00) (R1 := 0x401000000000001000002010001) (B1 := 0x10200000100010100000102020e00) ⟨1, by decide⟩ ⟨9, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_210_12) (leafNode_ok raw_210_13))))) (branchNode_ok (R := 0x1000000000001000000010001) (B := 0x10600000100010100000100020000) (R1 := 0x1000000000001000000010101) (B1 := 0x10600000100010100000100020100) ⟨0, by decide⟩ ⟨8, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_210_14) (branchNode_ok (R := 0x1000000000001000000010001) (B := 0x10600000100010100000100020100) (R1 := 0x1000000000801000000010001) (B1 := 0x10600000100010900000100020100) ⟨3, by decide⟩ ⟨11, by decide⟩ (by decide +kernel) (by decide +kernel) (branchNode_ok (R := 0x1000000000801000000010001) (B := 0x10600000100010100000100020100) (R1 := 0x1000000000801000000050001) (B1 := 0x10600000100010100000100060100) ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide +kernel) (by decide +kernel) (branchNode_ok (R := 0x1000000000801000000050001) (B := 0x10600000100010100000100020100) (R1 := 0x1000000000809000000050001) (B1 := 0x10600000100010108000100020100) ⟨3, by decide⟩ ⟨3, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_210_15) (branchNode_ok (R := 0x1000000000801000000050001) (B := 0x10600000100010108000100020100) (R1 := 0x1000000000801000000050401) (B1 := 0x10600000100010108000100020500) ⟨0, by decide⟩ ⟨10, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_210_16) (branchNode_ok (R := 0x1000000000801000000050001) (B := 0x10600000100010108000100020500) (R1 := 0x1000000000801000002050001) (B1 := 0x10600000100010108000102020500) ⟨1, by decide⟩ ⟨9, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_210_17) (leafNode_ok raw_210_18)))) (leafNode_ok raw_210_19)) (branchNode_ok (R := 0x1000000000001000000010001) (B := 0x10600000100010900000100020100) (R1 := 0x1000000000001000002010001) (B1 := 0x10600000100010900000102020100) ⟨1, by decide⟩ ⟨9, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_210_20) (branchNode_ok (R := 0x1000000000001000000010001) (B := 0x10600000100010900000102020100) (R1 := 0x1000000000001000000010801) (B1 := 0x10600000100010900000102020900) ⟨0, by decide⟩ ⟨11, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_210_21) (branchNode_ok (R := 0x1000000000001000000010001) (B := 0x10600000100010900000102020900) (R1 := 0x3000000000001000000010001) (B1 := 0x10602000100010900000102020900) ⟨6, by decide⟩ ⟨1, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_210_22) (branchNode_ok (R := 0x1000000000001000000010001) (B := 0x10602000100010900000102020900) (R1 := 0x1000000000001000000010009) (B1 := 0x10602000100010900000102020908) ⟨0, by decide⟩ ⟨3, by decide⟩ (by decide +kernel) (by decide +kernel) (branchNode_ok (R := 0x1000000000001000000010009) (B := 0x10602000100010900000102020900) (R1 := 0x5000000000001000000010009) (B1 := 0x10606000100010900000102020900) ⟨6, by decide⟩ ⟨2, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_210_23) (branchNode_ok (R := 0x1000000000001000000010009) (B := 0x10606000100010900000102020900) (R1 := 0x1000000000001000004010009) (B1 := 0x10606000100010900000106020900) ⟨1, by decide⟩ ⟨10, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_210_24) (branchNode_ok (R := 0x1000000000001000000010009) (B := 0x10606000100010900000106020900) (R1 := 0x1000000000001000000010089) (B1 := 0x10606000100010900000106020980) ⟨0, by decide⟩ ⟨7, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_210_25) (leafNode_ok raw_210_26)))) (branchNode_ok (R := 0x1000000000001000000010001) (B := 0x10602000100010900000102020908) (R1 := 0x1000000000001000004010001) (B1 := 0x10602000100010900000106020908) ⟨1, by decide⟩ ⟨10, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_210_27) (branchNode_ok (R := 0x1000000000001000000010001) (B := 0x10602000100010900000106020908) (R1 := 0x1000000000009000000010001) (B1 := 0x10602000100010908000106020908) ⟨3, by decide⟩ ⟨3, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_210_28) (branchNode_ok (R := 0x1000000000001000000010001) (B := 0x10602000100010908000106020908) (R1 := 0x1000000000005000000010001) (B1 := 0x1060200010001090c000106020908) ⟨3, by decide⟩ ⟨2, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_210_29) (branchNode_ok (R := 0x1000000000001000000010001) (B := 0x1060200010001090c000106020908) (R1 := 0x1000000000001000000050001) (B1 := 0x1060200010001090c000106060908) ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide +kernel) (by decide +kernel) (branchNode_ok (R := 0x1000000000001000000050001) (B := 0x1060200010001090c000106020908) (R1 := 0x10000000000010000000d0001) (B1 := 0x1060200010001090c0001060a0908) ⟨1, by decide⟩ ⟨3, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_210_30) (leafNode_ok raw_210_31)) (branchNode_ok (R := 0x1000000000001000000010001) (B := 0x1060200010001090c000106060908) (R1 := 0x1000000000001000000090001) (B1 := 0x1060200010001090c0001060e0908) ⟨1, by decide⟩ ⟨3, by decide⟩ (by decide +kernel) (by decide +kernel) (branchNode_ok (R := 0x1000000000001000000090001) (B := 0x1060200010001090c000106060908) (R1 := 0x101000000000001000000090001) (B1 := 0x1070200010001090c000106060908) ⟨6, by decide⟩ ⟨8, by decide⟩ (by decide +kernel) (by decide +kernel) (branchNode_ok (R := 0x101000000000001000000090001) (B := 0x1060200010001090c000106060908) (R1 := 0x101000000000001000000890001) (B1 := 0x1060200010001090c000106860908) ⟨1, by decide⟩ ⟨7, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_210_32) (leafNode_ok raw_210_33)) (leafNode_ok raw_210_34)) (leafNode_ok raw_210_35))))))))))))))))

private def V1_212 : Nat := 0x151515001517770777177700000777077f3f7f003f3f7f077f3f7f
private def VJ_212 : Nat := 0x151515001517770777177700000777077f3f7f003f3f7f077f3f7f
private def IR_212 : Nat := 0x100000001000000010001
private def IB_212 : Nat := 0x10001000000010000000100000000
private theorem meta_212 : checkColMeta 212 V1_212 VJ_212 IR_212 IB_212 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_212_0 : (checkPacked V1_212 VJ_212 8 128 255 255 254 0x100000001000001010101 0x10001000000010000000100000000 (.mk 0 0 [0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_212_1 : (checkPacked V1_212 VJ_212 8 128 255 255 254 0x100000001000008010101 0x10001000000010000000101000000 (.mk 0 0 [0x24005400632300620052434c0068004872220000000000620052003522237205, 0x734400])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_212_2 : (checkPacked V1_212 VJ_212 8 128 255 255 254 0x100000201000000010101 0x10001000000010000000109000000 (.mk 0 0 [0x44320022430023004250240004000000620063422600772b00252937, 0x7343004442743f2a2c000000000000646362430072004442757b2b1300000000, 0x62320022420043641500260035730d001d16006c00002263007f000000007200, 0x72630043006242000000006342004300227200000042220000000000000000, 0x6200744473420043002516002400722200000000006222420043730000000073, 0x42320022004300240063004700661600000000000000000000350463, 0x447200730022422324002f000000000543002422002350000032252b, 0x44200470000000000000000000400637200624222230029002d7b2c3f000700, 0x644463720062007323060005002400])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_212_3 : (checkPacked V1_212 VJ_212 8 128 255 255 254 0x100000401000000090101 0x10001000000010200000109000000 (.mk 0 0 [0x236200220063746600460004720075006800170742000000230062423d0057, 0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_212_4 : (checkPacked V1_212 VJ_212 8 128 255 255 254 0x100000001000000890101 0x10001000000010600000109000000 (.mk 0 0 [0x4372426800000000000000636200644322003200472800080038002d2b071303, 0x543320022000000000000221500352562000500262a002848004700000000, 0x4400636472006200732243232b570000004300720042000529320000000015, 0x726323006200223528000800464200482a0000000000000000007442, 0x47487a000000433300720023004228000000433300422f220068340e00000000, 0x6342004300000000006473006362004333002346000000003300230063623700, 0x6200670048003717002e2c000000433200370048000000334300230042000000, 0x2350004c0068490f000d2c220c000000000000000472007300226342004300, 0x150006005600537400794b5a0045350042000043002300424000290000440033, 0x3500056400130044004200004200000000000000000000431300233300622600, 0x23427200620005340044172c0068002822757b2b00003200000000002333, 0x1504000500743200222a0037170036000043004234001e163325000000000000, 0x64007363724200624400450005430000000000000000000063720062420043, 0x473437200426200631532007400220034332f000000000000, 0x4b7f0000220000000000000000220005444200437245731333007f0068240000, 0x15060000000000000000433322002300420032720062160f0068004815001f00, 0x4200000000000043132200447227002333004804006800000062006342004307, 0x2c000000000000422215740073433c3f00000000004333002300427200620000, 0x13006232002200534400450042006600434f0f002815001e17, 0x433004300420048000000003300237300325300130063006200680000220000, 0x130024005300])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_212_5 : (checkPacked V1_212 VJ_212 8 128 255 255 254 0x100000001000000090101 0x10001000000010600000109800000 (.mk 0 0 [0x4373630053007200623000580050004c0007000500290046001649002e2c220c, 0x2e002d00282c3d000000720062007400440042000000000000640013004200, 0x42000000423200000000000072006200742400040016060005422a22002f, 0x251300232b00000000000042620063002600551500053200222a007800471703, 0x3200300048002f7b00252b050000000000000000000062444342220032740500, 0x7a7333001f0400000000000000000053330043004200137223000400262a4500, 0x7213222c4233001f400000000000000062434423422200000000001300222c, 0x1d00000073620063007200422d2b000000220023420000000000006200630043, 0x42001323223c00000000000000231300422200767200250073752a16, 0x42220028001300460000420e0000000073622353000700006244002f002e2c17, 0x13007200622245002700790026160044004200000000000000620063007223, 0x4200752365004533150024740013007c006c221e007d7b00000000, 0x42130062720073230017000616070000])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_212_6 : (checkPacked V1_212 VJ_212 8 128 255 255 254 0x100000001000000010109 0x10001000000010200000109080000 (.mk 0 0 [0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_212_7 : (checkPacked V1_212 VJ_212 8 128 255 255 254 0x500000009000000010101 0x10001000000010200000109080008 (.mk 0 0 [0x350000426600056273000062400000000054736200634a4b004f4d24002e2a32, 0x331600173507370005000000420000000000002354720042007b007765000f07, 0x15742c004a004800434c002d0000000072004262006300000000000000630023, 0x4473720645004200756200783300490018007700540063, 0x7362242342220e00275700000000000073623300152435000000, 0x2c00000000000074736200632322370000000000000043232200424674243c00, 0x2515000564007324620063330042460026004322002e4b0028, 0x442342220000000024007323620042002272007e002e7c007700633300000000, 0x2200750027004e7300160662430050002e230000000000001500050024006400, 0x251524724200])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_212_8 : (checkPacked V1_212 VJ_212 8 128 255 255 254 0x900000009000000010101 0x10001000400010200000109080008 (.mk 0 0 [0x73636200654255004525154e004900004226002d2a0e0000422e23123338, 0x2e00000000000000000635150074006372004273000562450000000000000000, 0x437200620048001800466500006205000042780000000063430042620c4b4d00, 0x7205000000000000007473004300057242006263000000000000002574734200, 0x722200000000000032622400262a061700780000000000006362005222320064, 0x2f3700000072221b2300305200000000000000060065246200520064002616, 0x5f00000000420000000000006300037222006232000545003e0025004e00464a, 0x3004200721300241200220065007400620067004e0046490000122f, 0x6236450027350025292400001200420024460000000003421200244e4a000012, 0x120062006700656300644c0c000000000000000000051200034243002200, 0x72006200000000120023437900780028002a0000000000724212006463006200, 0x630064000c4a002f00464d231233000000000013002403004212007300226300, 0x51300426200152600463700454d002e00000000000045002524, 0x25224d0030002e0d002d2b2a00000000000000430063620052223224720500, 0x3c000000620042223f1800000000000000000000000063004362005232247206, 0x3246004e4a00000000000000006200420005001303222a1a4300262900280064, 0x2473435200620063320300452200252300287220000000006200520012002423, 0x2e00244c00000000000012054200220025242300285c00000000000000000000, 0x247273634323001300034200621200000000523200120003, 0x2500420500152300523200])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_212_9 : (checkPacked V1_212 VJ_212 8 128 255 255 254 0x100000049000000030901 0x10001000c00010200000109080008 (.mk 0 0 [0x600772f1300000000000042620064730072130018006700770005332e2c1f, 0x77006700450015330023224400002243000000000033003272006463420062, 0x2278007f002f004774007972007700002200000000007300630042620072, 0x1623002629070f004e0e00000022000000000000730042430033630062230022, 0x220077620067334c0000000000000062006343003300130022002b0057460042, 0x230000000000634300426200640068135a000000000000244200322300137200, 0x620042002277000000004222002d2c00000000422300282c4b000000002524, 0x620042004c49002e4d2a002724321a000000000000637200622442221d000023, 0x6a00687a00272a00006200000042220025290000000000000000003313002364, 0x6313620042002332002233490045002d242c1800770d00000000000063620064, 0x4323007200000000003200227200737f07007638008079000000000000000000, 0x2300136700000000003273620063422600300077293300000000000063006242, 0x720022620032650000000063430072006200422200231835000062250000, 0x432322002d38135a000000000000002473634223007200620000004262003200, 0x73006362242300422c2a000000000000007242006200740015002700172a0025, 0x64636200420015000524464322002e00770026297323000000000000000064, 0x6463134272007300151645002743050025242300000000000000000000, 0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_212_10 : (checkPacked V1_212 VJ_212 8 128 255 255 254 0x100000009000000030901 0x10001000c00010240000109080008 (.mk 0 0 [0x33723200227323620042670000000000007243426300622247161e, 0x6300722400624233230d36000000422200000000420043002f4b22002e230000, 0x73620063250045334200434b0047742c002822002e23000000000000, 0x257400154224732300000000004300740015733342000000000000, 0x660000000023132200000000000043331300422200232c001549004f07050000, 0x5e004f00420047000000630013430042706400000000000043132200237242, 0x33236f00000000000023320022004643242c07361f00000000002313220024, 0x2f2c0000000000256424233200000042245a0000000000002473720042320022, 0x15720074640042247323000000000062004222002324004f00, 0x2524231b000042465600000000000043331300422200232c004f070f, 0x422e003072007d0026293d3600000000222600000000002524230022290649, 0x2245005049600000000000000000000000647363423200222300130045432400, 0x2200000000230013004222002b004a0026250000000000002600431506001642, 0x232f0e00000000000013622200232e5d484c0000000000000064736200632313, 0x4313220023330032001545620065004264630066160000002200, 0x3355004500420000000000000000000062006413334542220025432429000000, 0x62224f0020006600000000000000000000736322230013620065351600260006, 0x4e0000220000000000000000647300421300233345152200252b0000000013, 0x22000000006200420023320022004a002d0027242c0000000000257424231b1a, 0x22002400430067006800777a00272a0000])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_212_11 : (checkPacked V1_212 VJ_212 8 128 255 255 254 0x100000009000000010901 0x10001000c000102000001090a0008 (.mk 0 0 [0x4e00002200000043420052002200003200230045000074220000322f2c7205, 0x430052232c0028002522001d2b7200000000000022240023722c002d2b006717, 0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_212_12 : (checkPacked V1_212 VJ_212 8 128 255 255 254 0x100000009000000010111 0x10001000c00010200000109080808 (.mk 0 0 [0x226800000000000000006473632300130003720062422415007d006d433d3c12, 0x4555430000006200000000000000246263721303002300222f000022420000, 0x13356400620068005742380000224e0000000022244215000000646300620068, 0x1a00000000000000006300720062422423000300220025291300000000002200, 0x835002a0025290077006700460000000000000042640066290025432b2432, 0x362320042282c000000332300130003450f1500000000000062006300224223, 0x240000030062470056004200302900000013000300620042222d000000001300, 0x3323000300000000000362002200422b002a4300000022002313000300002200, 0x202b400000003200624200640023004528002d2c0000000000000022247342, 0x73000318007838000023000300224535000000000000320022620042242a0030, 0x63226200424337242a00031800000000000000002332002242001363740062, 0x36200420026430025001300000000622200420025290000000000000000, 0x24432372006222000000000000420022320033002a7c00782472371a00150000, 0x522200000052220042170080002d7424001f0045000000000000000063420064, 0x726200])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_212_13 : (checkPacked V1_212 VJ_212 8 128 255 255 254 0x100000009000000010101 0x10001000c00010200000109080818 (.mk 0 0 [0x137274322f331200000000320073422300223d2c000000720062223c1a17361d, 0x630043007213422e0000000000000000000000656462004243550045257300, 0x230013423200222674007600465500350045002d240000000062, 0x7500787c7b2b00000000007300720013000342002543240037000000422200, 0x23006200227d000022807b000000130003627800000042220000000000320022, 0x220072003262000000000000006372006232030022002474130073006f700000, 0x13000342242200252b007800684300002300620022001300000000004342, 0x7d0000000000736263421b003c2d2400000000001200452443230000000000, 0x12300000423c00260003380000420000000000624212005200647b0003006d74, 0x320022620063231250001f007800000000000000647362006300134332, 0x201b1e0000000000000000620052327200422374220000000062223700680049, 0x1272007a003c0052002e3d004518300000000000000000257432002226234200, 0x63623200420022172500272c00681813001f334312000000000000420022, 0x1800000000000064730063726200220047002700420026740000220000000000, 0x2200420000001300620032423f5f004e006d000000423200224f3d00680048, 0x313320022004525000000000000160664005500234225000000220000007232, 0x620052320046454a250048005c72220000000072222c1300000000002300, 0x400000000300523200122a0000124d462900000063427d7422000000000000, 0x33230000006362004200001213003c3800001200000000620043004233120003, 0x7200770045742b002e0e002d0000030000000003004272001200250036004500, 0x326200633300130000320300490000322600000000000000433244620063, 0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_212_14 : (checkPacked V1_212 VJ_212 8 128 255 255 254 0x100000001000000010101 0x10001000000010208000109080008 (.mk 0 0 [0x2372006200000000000074430064030063720062241e003022001d0017070012, 0x43])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_212_15 : (checkPacked V1_212 VJ_212 8 128 255 255 254 0x20100000201000000010001 0x10001000000010000000100000100 (.mk 0 0 [0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_212_16 : (checkPacked V1_212 VJ_212 8 128 255 255 254 0x20100000401000000010001 0x10001000000010200000100000100 (.mk 0 0 [0x236200220004006372000200750068001707420000002300720062423d0057, 0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_212_17 : (checkPacked V1_212 VJ_212 8 128 255 255 254 0x20100000001000001010001 0x10001000000010600000100000100 (.mk 0 0 [0x455200440073630062752200250065720077006e004e00761e3736, 0x35001572002263520062005644004600430042304c00000000743372252b0000, 0x72522f004b000805000000000063620052004323223e35000000000000, 0x2633002300492200000000000000006352330023730076224500151f00420017, 0x2244004200240056004300007200000000000063006243720075640056006600, 0x2b004300252900262a0000000072634300620016003500000000000000234505, 0x67002622334c0000720062005200140000000000000000053300234414220024, 0x2b00000000000000002400140073437262005200630600553500280066007700, 0x4352004223002635004d0025])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_212_18 : (checkPacked V1_212 VJ_212 8 128 255 255 254 0x20100000003000000010001 0x10001000000010600000101000100 (.mk 0 0 [0x4c0068004800767222003800071b000073006300050000000564006318002f53, 0x334200440068004814008000704012001c0000000000005200440063006243, 0x43002705002523000000000000000000001505746300036200647323001343, 0x6372006242430027030000422e2c00000000000000647372150042, 0x6c00502a004a4e0e0000000000000015740062006472630043441300422d23, 0x1344000825001500270000000064720042620073006300054c0000427c140024, 0x64620063004543000000434200000062004313004200000000000062004200, 0x23005222004e002f0045004249002e2c3f370000000000420523130003000000, 0x5200232500150522000d49004a4e2a0000422f2c00000000000043, 0x445e0042004e004b504c0c002600000000635200430072006223002500000052, 0x4200242a4c003000262900000000002372000000000000635200626400692200, 0x5200000000000000350005330023224400250043151400])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_212_19 : (checkPacked V1_212 VJ_212 8 128 255 255 254 0x20300000001000000010001 0x10001000000010602000101000100 (.mk 0 0 [0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_212_20 : (checkPacked V1_212 VJ_212 8 128 255 255 254 0x20100000001000000030005 0x10001000200010602000101000100 (.mk 0 0 [0x55004400352505001543006263006400482c00470038002d2f071318, 0x25220005623574001548000042670000624700000000422200020000, 0x2f0007002e002d00757b2c000000000000004500253544004305001542020000, 0x230072004222000243160600000000000023720002004342002200480f007f00, 0x4400434225001500056200556300647422000217000000000000, 0x220002050025290000])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_212_21 : (checkPacked V1_212 VJ_212 8 128 255 255 254 0x20100000001000004030001 0x10001000200010602000101000104 (.mk 0 0 [0x73423e0000000000000000624200220063737200027400640075000523350839, 0x252416001523350050003f005800000000000022002353004372000200620063, 0x2200427200027323000000000000000000420026000605564400434500, 0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_212_22 : (checkPacked V1_212 VJ_212 8 128 255 255 254 0x20100000001000000030003 0x10001000200010602000105000104 (.mk 0 0 [0x422536000000000000746200644424001400237300530075350000422d2b3304, 0x2523080000000000001300144415000500237342000000420000000063006243, 0x4200237300620063001437002700360055350000000042003524001400, 0x233e00000000000043004473006200634200332300132a00063d080010200000, 0x73430013420062160064007600753400247928004800272a, 0x6200634323002428370000000000000042330053001305342300242b0000, 0x42550065050025730043004636007a003c005600351538062a29341300000000, 0x45550062630064004744460000427a0048000000000000000000160045330023, 0x15004555006444730023004766007663006200000000000000232505001500, 0x74006200630008004542004a0047164e007a0000000000000000002543003305, 0x2d2b0000420000000062421500257c001d0000430023004200000000000043, 0x250035260046424d0000422e000000000073620063004324423e000f0030, 0x5333150064234224002500270b00480005007a29002e732a0000004342000000, 0x4300330062420000000000000000000035446300])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_212_23 : (checkPacked V1_212 VJ_212 8 128 255 255 254 0x20100000001000080030001 0x10001000200010602000105000106 (.mk 0 0 [0x666a00622c0f0000000000000033721322002300420056444600660053700d08, 0x231300627200222a007679002629000000000000004222002464, 0x173740000000624200000000000022002b07002773230013002d2a3600503d00, 0x33230013175e0e00000000000000000000624200337323001324350005222a00, 0x631300233300720062440422002500242b4200000042654e370000004200, 0x1543234222000000000000730013636223220000004323001300330000000000, 0x62004216002800262322000000000000000000001372644463006200, 0x44340024000443004223003373620063002c004f460030002622002e2a375300, 0x4200450605002500264323223c000042000000006200000000000000, 0x26000000006372006200731300423f375e220000420435003000252b000000, 0x4845000042000000000000000000734362006333130023367a00780068340042, 0x24001463004313334500040042000042000000000072422300620046006800, 0x620063007443233c004f0000002400332300350015000400420000000000, 0x724200621600670076007e793400000000720062220023780067570040170000, 0x6200630074432300262a000000000000000043230022])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_212_24 : (checkPacked V1_212 VJ_212 8 128 255 255 254 0x20100000001000000030001 0x10001000200010602000185000106 (.mk 0 0 [0x22330014237a00252b00000000002200237242006273006355390453, 0x22004433004a004347002708002e2a0005730000726818000000002342220000, 0x2e003d6237006300007200000000004224620000000000000000256434002423, 0x2e563814340000000000000000347242006223220024747300000000732200, 0x2f23000000000000000000720062007300053544452242230013004600252b, 0x744000000424f00004228000000000062002700264442004900474e002e2a13, 0x6450035156300644217002573220016360029004730004d00280000422e00, 0x6313420062002500050015430044330000000000000000000000, 0x6472052b1773000022060000220b004800073300000000620063130042432f23, 0x64440048374f001f004c002e00474313000000000042220000000000636200, 0x68000800000044004262006300000000000000000042220015057472006263, 0x42004443727400797a0026050025297300004206000b17000700000000447263, 0x456400444300422c2a00000000000000000000000000003515636200640022, 0x4200000000004400250036003313350045430042400000000000350015000525, 0x22002400434e2c00262a1f000000330062004200440045160000004300720062, 0x3300236300724200620024222500450043002f1d2c2a1e0000000000, 0x72161500247400000000000045350500154324230030002d00252b0000000000, 0x3574646372006200730015165525004543232200000000000063006200457300, 0x446200631400040043422f570000422e2c363e000000000000000000000000, 0x48420000000000002613001400270016004345220025000062504400000000, 0x46490048002d001624002e005044003f360000000000000013250005440022, 0x352b000000000000000000000000057400641400040042726343006222002326, 0x7200370066171322002a420000224a44000042002265000000422275, 0x422200002200002200])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_212_25 : (checkPacked V1_212 VJ_212 8 128 255 255 254 0x20100000001000000010001 0x10001000200010602000101020100 (.mk 0 0 [0x75000000000000000064002444002353004372006273006500480045422215, 0x57374242322006444534200430063720062])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_212_26 : (checkPacked V1_212 VJ_212 8 128 255 255 254 0x40100000401000000010001 0x10001020000010000000100000100 (.mk 0 0 [0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_212_27 : (checkPacked V1_212 VJ_212 8 128 255 255 254 0x40100000801000000010001 0x10001020000010400000100000100 (.mk 0 0 [0x23000300227200622b7c44240015])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_212_28 : (checkPacked V1_212 VJ_212 8 128 255 255 254 0x40100000201000000010001 0x10001020000010c00000100000100 (.mk 0 0 [0x62000200742400220004630064006c6d001d7c2b002512002f0077006737001a, 0x7300136200633525004500154300230048002d24440000000000000000720042, 0x6300431372006200730076004500264442002524222000000042000000000000, 0x1344451542004300022d00000043007200624200022e2c120000000000000000, 0x2400047302630062000600270022260072471300000000000072007300, 0x482700074c000000000000000473433200020042004615000506002267000000, 0x43422200246200020000000000000024000473630200724200430062002200, 0x50044002474230072422273150080002f00757b080000000000000473, 0x623200020042430023004a2a00260075004500227349002f29000000000000, 0xf006000481816270007000000220002427f001f007e001d7c00000000000000, 0x7362006324001444450500252342223500000000000002000000422200230062, 0x430042464400262a00757b2200282c1300000000000000000000, 0x2300424600284400262a2200004200])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_212_29 : (checkPacked V1_212 VJ_212 8 128 255 255 254 0x40100000001000008010001 0x10001020000010e00000100000100 (.mk 0 0 [0x640044727300632322145246004543004200262a00804940004e0318, 0x2e230000000000000000647352006200634323722200000022000000000000, 0x42000000000000000063332252004300427600367274007c00282c002f, 0x6400447363527400052c0822720000630072006207002f002e2333, 0x5500351505006463745200000000000000000574006473635200, 0x2f001f007e007d23002d7a0078000000000000006444735200436300627200, 0x63435224722200000000000000006463520044734372220003004207004649, 0x6473])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_212_30 : (checkPacked V1_212 VJ_212 8 128 255 255 254 0x40100000001000001010001 0x10001020000010e00000108000100 (.mk 0 0 [0x3726640069002900464d005500272a002e002d2c00007200620052302b350716, 0x6200760003000000006300434200220000000000000052004272002200480067, 0x247220002d2b3500000000722200130026440000000000430052231300726400, 0x4600000042006300620022723000782c2a0003380000000000005222003374, 0x3000081333000000000000420023130062002200480029001837000600550027, 0x630072006200000000000000006414436200420063737200520074240d00, 0x372006200520022002300360029004640000000000044007322006300622372, 0x7343003374007c7b000000000000000044146200634372230003220000000013, 0x52005500232500734322004700277500657472240000000000005214002400, 0x372007500247b0028221e34000022252b00000000000000000062, 0x6313007222330003006252004300424f14002e002f002d2c000022247b, 0x6213720023222400000000220300136300620052000000000000, 0x720062140005002443030013])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_212_31 : (checkPacked V1_212 VJ_212 8 128 255 255 254 0x40100000001000000010003 0x10001020000010e00000109000100 (.mk 0 0 [0x587c5500000000630043624225007f73000000000000624215130023733e2b14, 0x54434002442004327000062471300006223001e1700004204000042305e00, 0x15646200630075160000000024420000000000000000356462006315, 0x1300434500230700666564004600240063624200004200040000, 0x23730000000000004400431500340024001800251300080066004662420000, 0x44241235000000000000001500050074001300046342004378007a005862006a, 0x73001522000000000000000000746300430064002362422b00587300750065, 0x4200000000422500057316001e17000000000000000043004424426313720062, 0x6300131200006200006200000000000000431300236273120022263e002e2c, 0x25000564247362])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_212_32 : (checkPacked V1_212 VJ_212 8 128 255 255 254 0x40100000001000000010201 0x10001020000010e00000109000102 (.mk 0 0 [0x4700034e002f007a00072a3834000000006372006200124200222d162c3217, 0x12002244004a0e0007002e0000000000000000725200622273001333004a0026, 0x1363234e007a006a2a00262900030000122f0000000033001300720003006242, 0x670d001d0000127a007f2a3f0000005203007200000000000000002200123300, 0x7200620000620000000000002300130072420062180046121500223d004a00, 0x72522d00000000000073006223120013420022004363007a006a000700470000, 0x4400720062000000000000725222001323000300434e002f002e2734000000, 0x72001200430044341300230024001f7c00000062002300722200000003006452, 0x670027422f000000224200432d2c000000002200422300282c1f0000000000, 0x35474e000000000022420043002515132e00000000004300250044132b004a, 0x6323001300726200052400250064444c000000000000241322002373630072, 0x23730043422264620063000062450050350000002342002237003e0000000000, 0x1368006500480008000750001e7c004616000022000000000000000000241300, 0x35002534320000520012302b0000000042000000000063007200620022420043, 0x62004200127424002272007e1e00787c00000000000072522200120003001826, 0x5000000000007343720062006342002225002d00000000000000000000634313, 0x240023274e004b004900480047])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_212_33 : (checkPacked V1_212 VJ_212 8 128 255 255 254 0x40100000045000000030001 0x10001020000010e00000109000302 (.mk 0 0 [0x1800002277002f7a2314000000000000006372006274001543422400162d345d, 0x2800770076006700000000000000447362420063220000000062006342730006, 0x732242622400630000620f0077006700000000000063624313007200424600, 0x620042240026002d001d13002a2200232700174a004d440000000000, 0x7c13000000006300724200620006322f000032772c340c1f0000006300620000, 0x4a44000042000000002242230000000000000000434224001462006373220072, 0x13002543002300000000000000000073006362060005004342451524220025, 0x4002e002d2a14320000000000000023140800787c4800282c00770000000022, 0x6444340024736200634223001300480017006636004500474e1e29002600, 0x2b2a00481400000013420022670000227734585e000000000000000000000000, 0x75440000006200070026220000000000000000450005430023422200444a0025, 0x4a34000000624200433060000000000000000413007364620022006500477200, 0x150500740064736300720022621400290077004400672642004e0046, 0x634322130062664900480029260046420000620000000000, 0x35740064246200720034220025000515000414736349560046422300, 0x42000000000000424600242c4300494a00770067292234000000000000000000, 0x4450000000000000000000046200630022131500255500674414434642000000, 0x63132500002200134539000000222647430000000000002200151300271436, 0x1524000413146273630072000000002229130000000000001400156462, 0x6442230048140000000000000015000573007414620063132500450000000000, 0x62420074630064000700262200000000000044636200])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_212_34 : (checkPacked V1_212 VJ_212 8 128 255 255 254 0x40100000005000000030001 0x10001020000010e40000109000302 (.mk 0 0 [0x420043152200351300235500256300622b0067004600322016, 0x42040005320075002272007414000c003425000000422200250032302b1300, 0x3800274526000642000000422243000062002246150000000000000063006243, 0x24002600475000000000000000000000000063350005730444003414220032, 0x80d001d180000220000000000000063437200620042320022004827000714, 0x7200620042000043004200000000000063720062044332004200560058003428, 0x29000000000000000015050062346323422200047e7a0000222e2a0000004300, 0x6700504e002f002d00760f000700003200220042000000420032237c007d0007, 0x6300237200224200430062000800660026000000000000226300624200, 0x2400144204132f00000000420004240014132e2c390000003200224200, 0x460005002644454200431506220025130000000043130042220025200000, 0x220025000574442463006423260046421a000000006242227f73000000000000, 0x1500750007560066000476004642230000000000000000000000007562450072, 0x2a220000004222300000000000000000000000050064446300720062220025, 0x420043731322007200237c5c002e2c14000000420000006200130014423f001e, 0x23000710002f0000220000000000000000000062006444457400040025150035, 0x26000622450072003505440062630064004615007542747673, 0x2622000032000000000000000062000545730072444200431500350000000000, 0x6372006224434200440069742b0025290600])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_212_35 : (checkPacked V1_212 VJ_212 8 128 255 255 254 0x40100000001000000030001 0x10001020000010e04000109000302 (.mk 0 0 [0x6443420044002e0e002d2c00000000004313006242004549006800485d141840, 0x13000343720062420044000000000000000000001574730500032300136300, 0x470045430048182c2a1400000000000072630062420043002500272300000000, 0x7362006300134300030000620000000003720063670073006400, 0x242b49002f2300000000000000000063004323007200624235242a4a0046491f, 0x5525004500152443000000000000000000006372006242050075744535001543, 0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_212_36 : (checkPacked V1_212 VJ_212 8 128 255 255 254 0x40100000001000000010001 0x10001020000010e00000109020302 (.mk 0 0 [0x43002544240000000000001352006272260046740064007e002e33222c551704, 0x3f22000000000000000044247363720062232215003e1e000000004200000000, 0x72006400630300232500454243003313004838002a2444525e00000043720062, 0x1300730027007672007542003024002f000000000000000000000005, 0x52003200230065637222000700800030006a1d007d002d742417000000000062, 0x43006232230022182b007800770006002d2472341e0000000000000000, 0x4323003352002500270079002674002d72242200002200000000, 0x74005223242216722b0000])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_212_37 : (checkPacked V1_212 VJ_212 8 128 255 255 254 0x100000101000000010001 0x10001060000010000000100000100 (.mk 0 0 [0x2233002300034200444b0008002d24003c17360016551513041a000a00190014, 0x63422400334622004d4400620000224e56000000000000000000000000637243, 0x4500257200056300530062002822002e73231d000000000000000072001600, 0x42004473240026222a004336720062150000000000000000000026442442, 0x2900280025742b0722351e000000000000002205247323720062000000000000, 0x23004200540074630058007624720062220000000000000000330023004246, 0x4323450042480027002800677424221700000000000000006473004333, 0x420063231574720062220000000000])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_212_38 : (checkPacked V1_212 VJ_212 8 128 255 255 254 0x100000001000004010801 0x10001060000010100000100000100 (.mk 0 0 [0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_212_39 : (checkPacked V1_212 VJ_212 8 128 255 255 254 0x100000001000008010801 0x10001060000010100000104000100 (.mk 0 0 [0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_212_40 : (checkPacked V1_212 VJ_212 8 128 255 255 254 0x100000001000000010809 0x1000106000001010000010c000100 (.mk 0 0 [0x722b350025230033320000002300222c00000000422200252900053620004808, 0x430042002627440028220000000000000000290026004756005544, 0x544230073434268000000000015056300236400725532130048, 0x64444323003362004200360065007375635672006d006e6a, 0x2e004d73290000000000000035734215002522290000000043237200420000, 0x4200236300530062001500053200250022001600792a0026])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_212_41 : (checkPacked V1_212 VJ_212 8 128 255 255 254 0x100000001000001010801 0x1000106000001010000010c000108 (.mk 0 0 [0x14252b0000000000000022007573007900447247002600252900430065243a15, 0x38002c00422e500000724e0030004d4c00000000000063433300620052227200, 0x1463335200430023220045000000000000624300443433002322, 0x2300262a63006200080076360006403400000000005214432300000052000022, 0x62223e3635000000002400142200232b0000224e504b00000000000022, 0x6600000023720062002275007f73000022004208000000000043226223002476, 0x23006200520042002200000000000000542472001443005200336322002300, 0x65434606002672240014220023250000000000002400142200232b004e4c3700, 0x20003e0008001e000022303500252b0000000000000000000000546200520063, 0x2352220000000000002400437200143322002300497300763600005255, 0x22000000000000007300436333002300620078220017722436003e3700000000, 0x640044246333002300435200624700277775006500252c0028721e0000522f, 0x25437232000000000000452300332b247200000000000000000000, 0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_212_42 : (checkPacked V1_212 VJ_212 8 128 255 255 254 0x300000001000000090801 0x1000106000001010000010d000108 (.mk 0 0 [0x727405443300677363007900180000000000620022006300724900467a4a2338, 0x443305737222630062740030003f00792a0008002e0026290000000000000000, 0x250015])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_212_43 : (checkPacked V1_212 VJ_212 8 128 255 255 254 0x100000009000000090801 0x1000106020001010000010d000108 (.mk 0 0 [0xe0008000023007200740000000000006200434b5937004900474a002e2c2238, 0x420000000000000000720062126300430026552542004500444b13002f002e, 0x435535001500451200220050002f4e004c0e4b2c00082a290000000062006373, 0x1242002200432313000000000000000000000063004400727342005333001300, 0x6300627200124300420000620012000000000072006200])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_212_44 : (checkPacked V1_212 VJ_212 8 128 255 255 254 0x1100000001000000090801 0x1000106020001010800010d000108 (.mk 0 0 [0x447333001300270000424a002000484e002d000824002e0000422f23123237, 0x230022004d38002d2c00504b0000000000442800174700061300000000000062, 0x7363120072224700671300000000226200634400000000632372006200000000, 0x72632300621200220018154424004345290025320000000000, 0x62006424004842220000000000000044430023007222001200247362006300, 0x44240053234200326200220063723e4c330000227f730800000000, 0x48007500351500252300004200000000000000644424630062422300720000, 0x4873000000230062320042002200000000000000006300724300530062052432, 0x22000000006300624200530000726800434c3300003226002e290025004d00, 0x534323006232])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_212_45 : (checkPacked V1_212 VJ_212 8 128 255 255 254 0x100000001000000090801 0x1000106120001010800010d000108 (.mk 0 0 [0x62420043122f2c13000000000000006200634372220012230026000d2c1d373d, 0x33723200122e000000000000001500052423004212002244433e000000006300, 0x50023220012433200424c00001200000000124200434c000072302400000000, 0x50380800004270000d20120000000000004222004500262324000000000000, 0x630043003323420013720062654522002500000000250015242332, 0x7362006300724500150042160026050025244323000000, 0x42681800004300420800000062422f44002e2332130000000000230072324463, 0x24720062634342004a5800262928002700170000000000000000450574244372, 0x7200620074240025001505163a42004a002d2c00000000000000000000056400, 0x7200426200740064280048001737002644002e00004200000000000000000063, 0x4246002644002824002f001f22000000000000000000000563003373001543, 0x53360000000000000062330016442223004d00282c3808003e00000000000043, 0x2600676400652900680000000000000000006372006273234222003229007600, 0x23724562006500054422081532000000000000004232002263004300444700, 0x2262630072200000000043622276000022663600000000000000006433, 0x470000000000000000000024730063337262220023004318004d4c00302b3700, 0x62720000000000330023726200432229370000000043220005006700262900, 0x447224430000000000000025240006460026572700474422002f2c0000000043, 0x63620064442400737242220000000000006200633300232443220000000000, 0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_212_46 : (checkPacked V1_212 VJ_212 8 128 255 255 254 0x100000001000000010801 0x1000106000001010000010d080108 (.mk 0 0 [0x726200420043002524000000000000423505002500164a00472436002f231217, 0x220000000000523245220043002529004f4b002d74241a00000000006300, 0x150572000000000000620052006300781800470027742329002622004f000000, 0x6200420063150005737274000600770067361233000000000045350043002500, 0x723200003200000000000073320072247b077400302200000000000000, 0x4b58000000000000000000227263006232002523003000424c00444a00767952, 0x4312002555422f002e2c00000000000000007412726300646200422900252345, 0x24720042007343006323120022620064350015004c002b0047254e0000000000, 0x74730063626400440043120027450500252300001200000000000000000000, 0x2e2c0000000000240042004362231276000000622380790000000000000000, 0x7262220012002363006400474e002b25004500444b0000422f, 0x7222001200230062730000000063430062001272002200])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_212_47 : (checkPacked V1_212 VJ_212 8 128 255 255 254 0x100000001000002010001 0x10001060000010100000100000900 (.mk 0 0 [0x2])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_212_48 : (checkPacked V1_212 VJ_212 8 128 255 255 254 0x300000001000000010009 0x10001060000010100000102000900 (.mk 0 0 [0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_212_49 : (checkPacked V1_212 VJ_212 8 128 255 255 254 0x300000001000000010001 0x10001060000010100000102000908 (.mk 0 0 [0x1e3c00000000000000005473430063232465004572006200000072221d00071b, 0x7a494a034c3834000000004300037200622200000000002403006372006222, 0x62302b0000224e130000000000641300721400230062002200000022130072, 0x78006200000000000033002300720074006700762206002629350025142000, 0x23004900070000232d7400000000000073004372243300230049006700256316, 0x222e00007243000000330072222f230000006200000000000072246300432200, 0x440562002253334e00000000000035002515000574004453640072070000, 0x74006473052235724463004700624a002a00253300000000, 0x7333001372002268000000000000003505001500644433004373005363000000, 0x132330002e2a0003004a000000232200130003007200626e6a000000000074, 0x6323530000224d4c0000000022000000000000007472006263005300644433, 0x28000800772400141337004e0000000000220005290028004400430067002764, 0x6474007300152263720500620025230000000000007222000506005535002500, 0x22260062002523000000230022004649030a1c000000000000000000454400, 0x140043070000221d0e001e0000222500302b36000000000000006333004372, 0x7300542472001463004333000322004413002300001300222d00000000237222, 0x530043720013000300620022004647006b650000000000000000000000, 0x220062630064243a0b1513190053000000000043003323220013000372000072, 0x454433002300432205002700070035006574240064000000000072, 0x46002655254432430042006300330023740035007300647200622422000000, 0x622200230026004e00006228002f006e2c0b1e003e1600000000000000000000, 0x64004443030063002332002272006200692c0000000000000033320064246300, 0x45740064230036430026002563003372222b370b2400000000000000, 0x640000000000432223721e003f00620000000000220033720062000000000000, 0x6002325730063430027725500754400450035227400, 0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_212_50 : (checkPacked V1_212 VJ_212 8 128 255 255 254 0x100000801000000010001 0x10001060200010100000102000900 (.mk 0 0 [0x434200000000000000000004720062007515730025220002237a007800684235, 0x23007200620015])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_212_51 : (checkPacked V1_212 VJ_212 8 128 255 255 254 0x100000009000004010001 0x10001060200010900000102000900 (.mk 0 0 [0x634362225400442300464a00450068003772000000006272221d0007, 0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_212_52 : (checkPacked V1_212 VJ_212 8 128 255 255 254 0x100000089000000010001 0x10001060200010900000106000900 (.mk 0 0 [0x58006716002600472a0008131779000000006342004372030000422e002f2c12, 0x63000600420000007362006300720800070000430042000000006200632900, 0x2353000042000042000000000000741342004464006373003300720006000062, 0x27000664000042500068330000624d00434b0000007200226200632f0000222e, 0x6300000062220000002200000000000000740044007226000562220847006700, 0x43620023000544330013227500357a00030e00687800006200, 0x4400257262734322142300000000437200420063620064130047001707030000, 0x64444372142200242b13001f004e001e0e000500000000000000000000050064, 0x745462247200632300262a6b00680058220016000000000000000000636200, 0x4a130000222e00000000002233726300622f2314000000000000000000000025, 0x35002500150044434274002272050062630000006372642c3700006247004c, 0x7400444300330072647363006207000000002200000000000000, 0x62000000000064630062002625001500007200622b00680045354e00504233, 0x62630064000000000073637200226249000000000000003515002505634473, 0x150064446343006222730074006566007e000d0076727a1d0000000074007372, 0x137263430062742c0000130062792a0018000000000000000000000045003500, 0x63007262004443130000000000447300336343006200130000000000000044, 0x740054734300330023636200642200271624721e00000000, 0x4300230062007600757335220047200000234e004950722400252b160000, 0x720062302b0000000000006200634323003372240000720000000022000000, 0x220000220000006222000000002272006224170000227d157400007200622d00, 0x4200])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_212_53 : (checkPacked V1_212 VJ_212 8 128 255 255 254 0x100000009000000010001 0x10001060200010980000106000900 (.mk 0 0 [0x631348000000000000005535001562004200637213002343004803002e0e2c12, 0x436200421305006a28000772792a0008290000422d0000006200, 0x2700072c640063235300000000130003430062420044005300330000000000, 0x4800272472031d000000000000000000002205006266002572003777004417, 0x3300232274002724721e160000000000000063430023001342002200542a0078, 0x4322450027560036000d00483500002225722b74240000000000000043, 0x6400000000006200634372221c54000000000062006343722200000000000000, 0x26002563222b06000000000000000045004362227424007363721e33002800, 0x3006274222a43002629000000000000007243006200080067, 0x2343722b742400000000000000250074442300137200240026224a0317200a, 0x222e0080400000223f0e5e000000000000000000000000453562220025001505, 0x221300262a000000000063420044737200130000000045430026440024220000, 0x2f0000620300251400242b007613060000000025232200000000000024001443, 0x63720000000000006362004414432300030000000042002200434b0026000072, 0x24222a16000313350508000000000000004300050014224400247362004200, 0x2c14000000000000000000431400247362006323722200000000000000431423, 0x23220013720300000000000000230003622200434400420036004d4f002f002e, 0x437200624422002400454b031c00000000000000730043620063, 0x7002e2c14000000000000000063420068720500250043002f0e4b0007002e23, 0x22620064004500474e00000000630013720062420022004300032d17002f00, 0x230003224e0000622d002f002e2c350000000372000000000000006333000342, 0x2c14000000000000000064006362431423002472221e00000022000000000043, 0x456263640044432335001505167472000d007c22, 0x62002500150500000000000000256423170026160015052c7222000000722200, 0x4300000000630023])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_212_54 : (checkPacked V1_212 VJ_212 8 128 255 255 254 0x100000001000004010001 0x10001060200010908000102000900 (.mk 0 0 [0x637200627300532300454200252200000000007323422235003d0037, 0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_212_55 : (checkPacked V1_212 VJ_212 8 128 255 255 254 0x100000001000000030005 0x10001060200010908000106000900 (.mk 0 0 [0x724200234700000000000000637200624243130023004f4c000062463f2c17, 0x130015440062630064187e0000230013000a00647f7c000000006273, 0x63430062004200000000004424000462006343004200681872002d00071300, 0x62006400550007002d00262900004238002f18002e0000000500640024620000, 0x7262000500070023002b006616000000722300000000000000437200422356, 0x2400042300134300424900680055004818000000236200000000047300630013, 0x2400040062721300237900473600302b00000000000000000072007300636244, 0x2400047200737c00767900001300721f2c000000000000000000644463430042, 0x420000000000000000000000001513002300057444436200420064])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_212_56 : (checkPacked V1_212 VJ_212 8 128 255 255 254 0x100000001000080030001 0x10001060200010908000106000904 (.mk 0 0 [0x22000223002d2c04000000000000003323001344240004007222000229405938, 0x72230013006244240042320002261600004222290f000000000042, 0x6223007200000000000000002544004500474600484e002d2c00422400622300, 0x3500550015323300000000000000007442004400244364003373005300136300, 0x7300332300426200635300133200220002762979000000000000630062420044, 0x3362000000000000000073626342330013233200220053000280000000000000, 0x3300430013452400255000000000004342003272000200750022007465002500, 0x3200022e00000000000500420064744423003322000000000000050072730063, 0x250033726463005300132473233200020e000000002372, 0x42004443005300332373726432000200550005003000484d002d24, 0x6332002200020000000000004362006473007242005500443200020000000000, 0x4223320002001315000426000644002200004225000062500030290000000024, 0x25050015444300421679290027240004230026000000000000000000000524, 0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_212_57 : (checkPacked V1_212 VJ_212 8 128 255 255 254 0x100000001000000030009 0x10001060200010908000186000904 (.mk 0 0 [0x24200226400000000330042001332002272006200632d00006248002e2c10, 0x4400433300234232006263002213000000004313420023003502000000320062, 0x33420023320053006200062a270026737b002229000000000000, 0x1f0f1500752a007f7c2c00000000230013002267270068004800370064000000, 0x4716171500020025000000000000006300237232002200620002006500061800, 0x42002244004300670006003700])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_212_58 : (checkPacked V1_212 VJ_212 8 128 255 255 254 0x10100000001000000030003 0x1000106020001090800018600090c (.mk 0 0 [0x2500154344050073636224350048002a00464274007e007d00777a001f133a, 0x6734235240025005333570076003b237a00480000000000000000000000, 0x4235240025230000000000000000])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_212_59 : (checkPacked V1_212 VJ_212 8 128 255 255 254 0x10500000001000000030001 0x1000106020001090800018600090e (.mk 0 0 [0x3200620000000000000062007242220005086500456473008000757917002555, 0x3200220000000000002342220000004224003300320022722964000000724200, 0x72236200420044290077006733004347002d2c002724000e0057, 0x4573724300624400421507002624233200223e00000000, 0x66333600000000320022002300787c2c3b0000000062006300722423570000, 0x3200220000000000620063237200227929002e2c000000000075620072740073, 0x73620063])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_212_60 : (checkPacked V1_212 VJ_212 8 128 255 255 254 0x10100004003000000030001 0x1000106060001090800018600090e (.mk 0 0 [0x230013426f5c3300000000004313002300420027240018006744550000422e2c, 0x2a002700000000564442230000000000440024006263422300137f0000000044, 0x72006242250500151379232900272457000000000000630043130062420044, 0x720000000000000073620063250045424443004617233a000000000000000000, 0x432300422d000000000000000000644473424300631315000562006a00007300, 0x4200000000000026000665000535440023420045004f4300000000440024, 0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_212_61 : (checkPacked V1_212 VJ_212 8 128 255 255 254 0x11100000003000000030001 0x1000106060001490800018600090e (.mk 0 0 [0x7263006206001645003505420043151324002f002e233a1736, 0x62331500057300134342004400000000007264006600757300, 0x45000533002315003500134342004400001327002d2400003300132e29, 0x62420044006300270035000515006700260006004713002d24000035000000, 0x464729002d2c00272416000000000073634300720062003300420000000072, 0x4433420043472c00052a0027240000000000634300620042000000430023, 0x63001343002300620042001815006744000000000000])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_212_62 : (checkPacked V1_212 VJ_212 8 128 255 255 254 0x10100000003000000030001 0x1000106160001490800018600090e (.mk 0 0 [0x130062150025000544244323004200000000004544432400422b004829563d35, 0x422d242c3300000000630062004617000000000000000000007372646300, 0x48002618000000000043137200630062004842004500150500004300422e0d, 0x4200444d00004227000042780000426838000000007200620073234200430013, 0x4318003717240000004200000000007362006342230000000000630072006236, 0x16006800772400256729004717130000000000000000730013626300444200, 0x150523000a005838000000001800664442250000000000734323007200420036, 0x44230042002818002724433e0000004200480000000000000072630062444500, 0x6300722a00272300000000000015002700254400460524231606000000000000, 0x2c002723000805001500002300422e2924002616000000000000640024736200, 0x62640066420045244300000000420000000000000063720062250045420043, 0x250015746343620064730072006636242300000000000072, 0x4400463a15242600000000000000622326420043450007002c0038242e290000, 0x462c600000000000331300230000000000000000000673336342004345360016, 0x4500250005737264632300130062154424003343004200000000420047004844, 0x4600000000003300130005730023724268004818400000000000000000000000, 0x56444002463330013420043230062000000004544430042, 0x24330013420043230047444e2c00000000000044730072422300130005080057, 0x63001300430033007223000043003300134f002e000000000000000000450046, 0x736200])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_212_63 : (checkPacked V1_212 VJ_212 8 128 255 255 254 0x10100000001000000030001 0x1000106060001090a00018600090e (.mk 0 0 [0x4200000000000062420022006572004345002500730018007700670047443735, 0x63720062241300237b00160028007622002e360025003d2b, 0x73632300137200687b74007e620000226a00006250002f2c36420000, 0x6222000063006200002200000000])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_212_64 : (checkPacked V1_212 VJ_212 8 128 255 255 254 0x100000001000000030001 0x1000107020001090800018600090c (.mk 0 0 [0x430023630062423625494b004a00454e0d32002d002e242c37, 0x42320022000200442400000000007323000200130022420000004200, 0x2300000000004463422300137f000000000044007273230013426f002e2c3f32, 0x4200441f002e2c0000000000130015620042004500442a002700000000564442, 0x442400136200350045634200434e0d007a006a2a00000000250005156200, 0x431300720023490046422c5e0000000042004418240000007342000000000000, 0x1300022400224200000200000000000000000000150200052425736400630045, 0x634313002362000013720000627e2c49420000000000000000350544732300, 0x73620063431302002300222800180000000000000200240073, 0x62220002])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_212_65 : (checkPacked V1_212 VJ_212 8 128 255 255 254 0x100000001000000010009 0x10001060200010908000106020900 (.mk 0 0 [0x260006720062225900150000000000006342005323720062221c37333a0003, 0x4300137200623505420025731400232200242b004d007744000000, 0x220023427b2b00000000000006002613422c002822145c3e0035000000000000, 0x22001453004300630013720062420000227e00757b0000000000002400290075, 0x62450025006400634423422235003d00480800000000000000000023002473, 0x4500250015006442434473006323720000000000237200624222000000000000, 0x2200])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_212_66 : (checkPacked V1_212 VJ_212 8 128 255 255 254 0x100000001000000010005 0x10001060200010908000106020908 (.mk 0 0 [0x454200082200272400000000006343720062223e160000000000244342221502, 0x5646440036002600066500557443006300647200622500, 0x62420022171400000000007200622200430025002744231c00470700000000, 0x63430072001322002a240026001544400000000063006243725e000000002372, 0x36002600553500430063622200420064007624721300000000000000736200, 0x73720042620064240000000000000045154422240035002523000000000000, 0x22147200237300637c00801e000000000000000000552225004574006313, 0x420000000000006372006242002200444d43002d2c00471314004e00000000, 0x252223005500450064444372004273620063008000000072006222, 0x72000000000000726200447400642200757b0008380035193600165400000000, 0x6343232200130062])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_212_67 : (checkPacked V1_212 VJ_212 8 128 255 255 254 0x1000000050000000d0001 0x1000106020001090800010602090c (.mk 0 0 [0x7200622d24000000000000000055252244150005430042002d004724673217, 0x50d000000000000646372006200550046004342004800277300740044282c00, 0x7200624200220043002700000062004200220044004d2b0a0b00000072004262, 0x3700050d19000000630072430062000000000015437200420022620000000063, 0x224300425000000000000000000000154473726462006343004200454900, 0x4200004267000000000000000000156444724300056300622c46002800470000, 0x64720073630062020005442224004345004700070076002656, 0x644463004372006222000208001815242b004800000072220002470000, 0x6342350055257200220f00000062722d003024593200000200000000000000, 0x644463420022004300620067004800474e55000000420006720e0000000000, 0x2200002244004c007700474a004b0b0d000000000043454422060000000000, 0x43007200000000000000004362004200647300762500222c0078722b00000042, 0x72006200424900473600464a004b0d0000622d000f0030240b00000000620063, 0x2400000000350500254300000000720073450047002543000000000000634300, 0x220002006475687200770067245900000000000000220042004d0d7c0078722b, 0x2600062500450500430046222442002f004d44000000000000, 0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_212_68 : (checkPacked V1_212 VJ_212 8 128 255 255 254 0x1000000010000000d0001 0x1000106020001090c00010602090c (.mk 0 0 [0x2d362c0b0000000042003500240007002623000d00252b0000722267004717, 0x4200000000000000736343002300720062220024002f27000700262900002328, 0x6400084000004200430000230022006400000000000074630064002373622b, 0x640063004543002f002e2c000000000000007222060036760066001543005562, 0x2e002d2c000000006343007200622340360b0000006200000000236200220069, 0x7300726200632300000000007224002f5c640066004c004700454300, 0x73636200640076002675354200454300152f2c0000230022, 0x43007222002724002e3e00000000000000000064447362006300724323222406, 0x634323006200722200272400261d000000000000006200644473, 0x2300227227004744000000006272223a00000000634300720062224000004228, 0x730062006372230026052200252b444000000072006222000000000000240073, 0x622200000043007200620000004300230022722b24002e2c0000000000000000, 0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_212_69 : (checkPacked V1_212 VJ_212 8 128 255 255 254 0x100000001000000050001 0x100010602000109080001060a090c (.mk 0 0 [0xb00000000000000000063432342220033720062007a3a24000a003700350215, 0x7764600250026550035447343007222657400000062722d2432, 0x420000220000000000006362237222000705000d54000000440062227d000000, 0x22000000000000000000001772007573006362000755226400054400354300, 0x444200546200630005330023004300270007007f003574722422000072006200, 0x7472243222000000000000000000000000005600460073750065002625004564, 0x3e16000000000000000000000033002362434400451800270046002600650035, 0x255433722f322c000000000200227200752c3b1e000000000024224302, 0x6200000000720073004333226c637454000000430072226e000043280b0000, 0x45002564442472007362432200000042230000000000720073004333220023, 0x634333002372004262002264007e00692b7c002d0000000000000000, 0x25424463720073023300262400230049006e007d006274542200002200000000, 0x4500254472007300434200000000734342003300230000000000000000004500, 0x2400000000000025543300230200000000000000000026000675646200020065, 0x6272222700282c740000000000006222460055004b00360025722b0b, 0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_212_70 : (checkPacked V1_212 VJ_212 8 128 255 255 254 0x10100000001000000090001 0x1000106020001090800010606090c (.mk 0 0 [0x15000563720053622422070025747e004d0000222f3373233200020a18, 0x3500250005642400446253722215002d00262a38000000000000, 0x537f720000000000000053242200052b00780048160025725e000022000000, 0x251524000564635c0000000024530063420022006208000000002463420022, 0x5800000000000063420022005300626f4b004800750000000000000065450035, 0x434500424c2400255e0000000000002500740053722200150047004543445d, 0x4322004d003b001e002d562400050055750000000000000000004472625322, 0x5343420022005529640063004400276572080000000000004462, 0x4b004743280000222f000000000000000063430053620042740724722e0000, 0x3b3a0000000000006222000000430042460044000000000072006242002224, 0x4842747333005e3e000000000000000063420053720062732205002523370050, 0x447300634223220000000000000023226200640043006a007d00, 0x430053006272005500362426237b0075223b73383200020a0000, 0x63005362742e0000624d000000000044420022005324332f230d0000, 0x250036724a00685e0000000000004500350025634200220072005362247e33, 0x62000022000000002262004250006d6f72007f00000000000000532200272624, 0x4524002574630053620064004c0047007543000000000064004453220024, 0x56230036720075000022685e000000006200640025002c360048330000000000, 0x244200223300722f2300002200000000000000002253004200257433440046, 0x6400442462530005220015722b33000000330015220005004375000000, 0x620005157400721f07007f00000000000024007264625322002e002d00000000, 0x42002272000000000000535500251574007229000000000000002463430053, 0x22006200420065000574662300000000620063330015740072001f000e0000, 0x62007522650063007700672433002e0005000000002342223e3a000000000000, 0x4425001524002c23422200000000000000005342237200])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_212_71 : (checkPacked V1_212 VJ_212 8 128 255 255 254 0x100000001000000090001 0x1000107020001090800010606090c (.mk 0 0 [0x6343220023724200620077005700174437005000000023420802, 0x4600262a007f002f002e00282c3f000000000000242200252b49004642003500, 0x2463430062722f38000000000063720062420022000000000024430023220042, 0x282c2a3e0000000000001500057363002224004400272a1800000000000044, 0x4462450025634200220043006a00282c732a002d240000000000004573004424, 0x6362220044720000220000000043006272220000000000000000000006150564, 0x623500251524000573002229004d002f00000000230062722200000000007300, 0x637200])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_212_72 : (checkPacked V1_212 VJ_212 8 128 255 255 254 0x100000001000000010001 0x100010602000109080001060e090c (.mk 0 0 [0x6342170076003600260053730025222374167200752435000f, 0x57353442400420026002823007f2218007e007d7400000000, 0x42005400250064246372730053232200])).1 = true := by decide +kernel
private theorem cert_212 : NodeRefuted V1_212 VJ_212 IR_212 IB_212 :=
  (branchNode_ok (R := IR_212) (B := IB_212) (R1 := 0x100000001000000010101) (B1 := 0x10001000000010000000100000100) ⟨0, by decide⟩ ⟨8, by decide⟩ (by decide +kernel) (by decide +kernel) (branchNode_ok (R := 0x100000001000000010101) (B := 0x10001000000010000000100000000) (R1 := 0x100000001000001010101) (B1 := 0x10001000000010000000101000000) ⟨1, by decide⟩ ⟨8, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_212_0) (branchNode_ok (R := 0x100000001000000010101) (B := 0x10001000000010000000101000000) (R1 := 0x100000001000008010101) (B1 := 0x10001000000010000000109000000) ⟨1, by decide⟩ ⟨11, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_212_1) (branchNode_ok (R := 0x100000001000000010101) (B := 0x10001000000010000000109000000) (R1 := 0x100000201000000010101) (B1 := 0x10001000000010200000109000000) ⟨3, by decide⟩ ⟨9, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_212_2) (branchNode_ok (R := 0x100000001000000010101) (B := 0x10001000000010200000109000000) (R1 := 0x100000001000000090101) (B1 := 0x10001000000010200000109080000) ⟨1, by decide⟩ ⟨3, by decide⟩ (by decide +kernel) (by decide +kernel) (branchNode_ok (R := 0x100000001000000090101) (B := 0x10001000000010200000109000000) (R1 := 0x100000401000000090101) (B1 := 0x10001000000010600000109000000) ⟨3, by decide⟩ ⟨10, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_212_3) (branchNode_ok (R := 0x100000001000000090101) (B := 0x10001000000010600000109000000) (R1 := 0x100000001000000890101) (B1 := 0x10001000000010600000109800000) ⟨1, by decide⟩ ⟨7, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_212_4) (leafNode_ok raw_212_5))) (branchNode_ok (R := 0x100000001000000010101) (B := 0x10001000000010200000109080000) (R1 := 0x100000001000000010109) (B1 := 0x10001000000010200000109080008) ⟨0, by decide⟩ ⟨3, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_212_6) (branchNode_ok (R := 0x100000001000000010101) (B := 0x10001000000010200000109080008) (R1 := 0x100000009000000010101) (B1 := 0x10001000000010208000109080008) ⟨3, by decide⟩ ⟨3, by decide⟩ (by decide +kernel) (by decide +kernel) (branchNode_ok (R := 0x100000009000000010101) (B := 0x10001000000010200000109080008) (R1 := 0x500000009000000010101) (B1 := 0x10001000400010200000109080008) ⟨5, by decide⟩ ⟨2, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_212_7) (branchNode_ok (R := 0x100000009000000010101) (B := 0x10001000400010200000109080008) (R1 := 0x900000009000000010101) (B1 := 0x10001000c00010200000109080008) ⟨5, by decide⟩ ⟨3, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_212_8) (branchNode_ok (R := 0x100000009000000010101) (B := 0x10001000c00010200000109080008) (R1 := 0x100000009000000010901) (B1 := 0x10001000c00010200000109080808) ⟨0, by decide⟩ ⟨11, by decide⟩ (by decide +kernel) (by decide +kernel) (branchNode_ok (R := 0x100000009000000010901) (B := 0x10001000c00010200000109080008) (R1 := 0x100000009000000030901) (B1 := 0x10001000c000102000001090a0008) ⟨1, by decide⟩ ⟨1, by decide⟩ (by decide +kernel) (by decide +kernel) (branchNode_ok (R := 0x100000009000000030901) (B := 0x10001000c00010200000109080008) (R1 := 0x100000049000000030901) (B1 := 0x10001000c00010240000109080008) ⟨3, by decide⟩ ⟨6, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_212_9) (leafNode_ok raw_212_10)) (leafNode_ok raw_212_11)) (branchNode_ok (R := 0x100000009000000010101) (B := 0x10001000c00010200000109080808) (R1 := 0x100000009000000010111) (B1 := 0x10001000c00010200000109080818) ⟨0, by decide⟩ ⟨4, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_212_12) (leafNode_ok raw_212_13))))) (leafNode_ok raw_212_14))))))) (branchNode_ok (R := 0x100000001000000010001) (B := 0x10001000000010000000100000100) (R1 := 0x20100000001000000010001) (B1 := 0x10001020000010000000100000100) ⟨5, by decide⟩ ⟨9, by decide⟩ (by decide +kernel) (by decide +kernel) (branchNode_ok (R := 0x20100000001000000010001) (B := 0x10001000000010000000100000100) (R1 := 0x20100000201000000010001) (B1 := 0x10001000000010200000100000100) ⟨3, by decide⟩ ⟨9, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_212_15) (branchNode_ok (R := 0x20100000001000000010001) (B := 0x10001000000010200000100000100) (R1 := 0x20100000401000000010001) (B1 := 0x10001000000010600000100000100) ⟨3, by decide⟩ ⟨10, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_212_16) (branchNode_ok (R := 0x20100000001000000010001) (B := 0x10001000000010600000100000100) (R1 := 0x20100000001000001010001) (B1 := 0x10001000000010600000101000100) ⟨1, by decide⟩ ⟨8, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_212_17) (branchNode_ok (R := 0x20100000001000000010001) (B := 0x10001000000010600000101000100) (R1 := 0x20100000003000000010001) (B1 := 0x10001000000010602000101000100) ⟨3, by decide⟩ ⟨1, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_212_18) (branchNode_ok (R := 0x20100000001000000010001) (B := 0x10001000000010602000101000100) (R1 := 0x20300000001000000010001) (B1 := 0x10001000200010602000101000100) ⟨5, by decide⟩ ⟨1, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_212_19) (branchNode_ok (R := 0x20100000001000000010001) (B := 0x10001000200010602000101000100) (R1 := 0x20100000001000000030001) (B1 := 0x10001000200010602000101020100) ⟨1, by decide⟩ ⟨1, by decide⟩ (by decide +kernel) (by decide +kernel) (branchNode_ok (R := 0x20100000001000000030001) (B := 0x10001000200010602000101000100) (R1 := 0x20100000001000000030005) (B1 := 0x10001000200010602000101000104) ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_212_20) (branchNode_ok (R := 0x20100000001000000030001) (B := 0x10001000200010602000101000104) (R1 := 0x20100000001000004030001) (B1 := 0x10001000200010602000105000104) ⟨1, by decide⟩ ⟨10, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_212_21) (branchNode_ok (R := 0x20100000001000000030001) (B := 0x10001000200010602000105000104) (R1 := 0x20100000001000000030003) (B1 := 0x10001000200010602000105000106) ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_212_22) (branchNode_ok (R := 0x20100000001000000030001) (B := 0x10001000200010602000105000106) (R1 := 0x20100000001000080030001) (B1 := 0x10001000200010602000185000106) ⟨1, by decide⟩ ⟨15, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_212_23) (leafNode_ok raw_212_24))))) (leafNode_ok raw_212_25))))))) (branchNode_ok (R := 0x100000001000000010001) (B := 0x10001020000010000000100000100) (R1 := 0x40100000001000000010001) (B1 := 0x10001060000010000000100000100) ⟨5, by decide⟩ ⟨10, by decide⟩ (by decide +kernel) (by decide +kernel) (branchNode_ok (R := 0x40100000001000000010001) (B := 0x10001020000010000000100000100) (R1 := 0x40100000401000000010001) (B1 := 0x10001020000010400000100000100) ⟨3, by decide⟩ ⟨10, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_212_26) (branchNode_ok (R := 0x40100000001000000010001) (B := 0x10001020000010400000100000100) (R1 := 0x40100000801000000010001) (B1 := 0x10001020000010c00000100000100) ⟨3, by decide⟩ ⟨11, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_212_27) (branchNode_ok (R := 0x40100000001000000010001) (B := 0x10001020000010c00000100000100) (R1 := 0x40100000201000000010001) (B1 := 0x10001020000010e00000100000100) ⟨3, by decide⟩ ⟨9, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_212_28) (branchNode_ok (R := 0x40100000001000000010001) (B := 0x10001020000010e00000100000100) (R1 := 0x40100000001000008010001) (B1 := 0x10001020000010e00000108000100) ⟨1, by decide⟩ ⟨11, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_212_29) (branchNode_ok (R := 0x40100000001000000010001) (B := 0x10001020000010e00000108000100) (R1 := 0x40100000001000001010001) (B1 := 0x10001020000010e00000109000100) ⟨1, by decide⟩ ⟨8, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_212_30) (branchNode_ok (R := 0x40100000001000000010001) (B := 0x10001020000010e00000109000100) (R1 := 0x40100000001000000010003) (B1 := 0x10001020000010e00000109000102) ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_212_31) (branchNode_ok (R := 0x40100000001000000010001) (B := 0x10001020000010e00000109000102) (R1 := 0x40100000001000000010201) (B1 := 0x10001020000010e00000109000302) ⟨0, by decide⟩ ⟨9, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_212_32) (branchNode_ok (R := 0x40100000001000000010001) (B := 0x10001020000010e00000109000302) (R1 := 0x40100000001000000030001) (B1 := 0x10001020000010e00000109020302) ⟨1, by decide⟩ ⟨1, by decide⟩ (by decide +kernel) (by decide +kernel) (branchNode_ok (R := 0x40100000001000000030001) (B := 0x10001020000010e00000109000302) (R1 := 0x40100000005000000030001) (B1 := 0x10001020000010e04000109000302) ⟨3, by decide⟩ ⟨2, by decide⟩ (by decide +kernel) (by decide +kernel) (branchNode_ok (R := 0x40100000005000000030001) (B := 0x10001020000010e00000109000302) (R1 := 0x40100000045000000030001) (B1 := 0x10001020000010e40000109000302) ⟨3, by decide⟩ ⟨6, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_212_33) (leafNode_ok raw_212_34)) (leafNode_ok raw_212_35)) (leafNode_ok raw_212_36))))))))) (branchNode_ok (R := 0x100000001000000010001) (B := 0x10001060000010000000100000100) (R1 := 0x100000101000000010001) (B1 := 0x10001060000010100000100000100) ⟨3, by decide⟩ ⟨8, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_212_37) (branchNode_ok (R := 0x100000001000000010001) (B := 0x10001060000010100000100000100) (R1 := 0x100000001000000010801) (B1 := 0x10001060000010100000100000900) ⟨0, by decide⟩ ⟨11, by decide⟩ (by decide +kernel) (by decide +kernel) (branchNode_ok (R := 0x100000001000000010801) (B := 0x10001060000010100000100000100) (R1 := 0x100000001000004010801) (B1 := 0x10001060000010100000104000100) ⟨1, by decide⟩ ⟨10, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_212_38) (branchNode_ok (R := 0x100000001000000010801) (B := 0x10001060000010100000104000100) (R1 := 0x100000001000008010801) (B1 := 0x1000106000001010000010c000100) ⟨1, by decide⟩ ⟨11, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_212_39) (branchNode_ok (R := 0x100000001000000010801) (B := 0x1000106000001010000010c000100) (R1 := 0x100000001000000010809) (B1 := 0x1000106000001010000010c000108) ⟨0, by decide⟩ ⟨3, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_212_40) (branchNode_ok (R := 0x100000001000000010801) (B := 0x1000106000001010000010c000108) (R1 := 0x100000001000001010801) (B1 := 0x1000106000001010000010d000108) ⟨1, by decide⟩ ⟨8, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_212_41) (branchNode_ok (R := 0x100000001000000010801) (B := 0x1000106000001010000010d000108) (R1 := 0x100000001000000090801) (B1 := 0x1000106000001010000010d080108) ⟨1, by decide⟩ ⟨3, by decide⟩ (by decide +kernel) (by decide +kernel) (branchNode_ok (R := 0x100000001000000090801) (B := 0x1000106000001010000010d000108) (R1 := 0x300000001000000090801) (B1 := 0x1000106020001010000010d000108) ⟨5, by decide⟩ ⟨1, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_212_42) (branchNode_ok (R := 0x100000001000000090801) (B := 0x1000106020001010000010d000108) (R1 := 0x100000009000000090801) (B1 := 0x1000106020001010800010d000108) ⟨3, by decide⟩ ⟨3, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_212_43) (branchNode_ok (R := 0x100000001000000090801) (B := 0x1000106020001010800010d000108) (R1 := 0x1100000001000000090801) (B1 := 0x1000106120001010800010d000108) ⟨5, by decide⟩ ⟨4, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_212_44) (leafNode_ok raw_212_45)))) (leafNode_ok raw_212_46)))))) (branchNode_ok (R := 0x100000001000000010001) (B := 0x10001060000010100000100000900) (R1 := 0x100000001000002010001) (B1 := 0x10001060000010100000102000900) ⟨1, by decide⟩ ⟨9, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_212_47) (branchNode_ok (R := 0x100000001000000010001) (B := 0x10001060000010100000102000900) (R1 := 0x300000001000000010001) (B1 := 0x10001060200010100000102000900) ⟨5, by decide⟩ ⟨1, by decide⟩ (by decide +kernel) (by decide +kernel) (branchNode_ok (R := 0x300000001000000010001) (B := 0x10001060000010100000102000900) (R1 := 0x300000001000000010009) (B1 := 0x10001060000010100000102000908) ⟨0, by decide⟩ ⟨3, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_212_48) (leafNode_ok raw_212_49)) (branchNode_ok (R := 0x100000001000000010001) (B := 0x10001060200010100000102000900) (R1 := 0x100000801000000010001) (B1 := 0x10001060200010900000102000900) ⟨3, by decide⟩ ⟨11, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_212_50) (branchNode_ok (R := 0x100000001000000010001) (B := 0x10001060200010900000102000900) (R1 := 0x100000009000000010001) (B1 := 0x10001060200010908000102000900) ⟨3, by decide⟩ ⟨3, by decide⟩ (by decide +kernel) (by decide +kernel) (branchNode_ok (R := 0x100000009000000010001) (B := 0x10001060200010900000102000900) (R1 := 0x100000009000004010001) (B1 := 0x10001060200010900000106000900) ⟨1, by decide⟩ ⟨10, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_212_51) (branchNode_ok (R := 0x100000009000000010001) (B := 0x10001060200010900000106000900) (R1 := 0x100000089000000010001) (B1 := 0x10001060200010980000106000900) ⟨3, by decide⟩ ⟨7, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_212_52) (leafNode_ok raw_212_53))) (branchNode_ok (R := 0x100000001000000010001) (B := 0x10001060200010908000102000900) (R1 := 0x100000001000004010001) (B1 := 0x10001060200010908000106000900) ⟨1, by decide⟩ ⟨10, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_212_54) (branchNode_ok (R := 0x100000001000000010001) (B := 0x10001060200010908000106000900) (R1 := 0x100000001000000030001) (B1 := 0x10001060200010908000106020900) ⟨1, by decide⟩ ⟨1, by decide⟩ (by decide +kernel) (by decide +kernel) (branchNode_ok (R := 0x100000001000000030001) (B := 0x10001060200010908000106000900) (R1 := 0x100000001000000030005) (B1 := 0x10001060200010908000106000904) ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_212_55) (branchNode_ok (R := 0x100000001000000030001) (B := 0x10001060200010908000106000904) (R1 := 0x100000001000080030001) (B1 := 0x10001060200010908000186000904) ⟨1, by decide⟩ ⟨15, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_212_56) (branchNode_ok (R := 0x100000001000000030001) (B := 0x10001060200010908000186000904) (R1 := 0x100000001000000030009) (B1 := 0x1000106020001090800018600090c) ⟨0, by decide⟩ ⟨3, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_212_57) (branchNode_ok (R := 0x100000001000000030001) (B := 0x1000106020001090800018600090c) (R1 := 0x10100000001000000030001) (B1 := 0x1000107020001090800018600090c) ⟨5, by decide⟩ ⟨8, by decide⟩ (by decide +kernel) (by decide +kernel) (branchNode_ok (R := 0x10100000001000000030001) (B := 0x1000106020001090800018600090c) (R1 := 0x10100000001000000030003) (B1 := 0x1000106020001090800018600090e) ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_212_58) (branchNode_ok (R := 0x10100000001000000030001) (B := 0x1000106020001090800018600090e) (R1 := 0x10500000001000000030001) (B1 := 0x1000106060001090800018600090e) ⟨5, by decide⟩ ⟨2, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_212_59) (branchNode_ok (R := 0x10100000001000000030001) (B := 0x1000106060001090800018600090e) (R1 := 0x10100000003000000030001) (B1 := 0x1000106060001090a00018600090e) ⟨3, by decide⟩ ⟨1, by decide⟩ (by decide +kernel) (by decide +kernel) (branchNode_ok (R := 0x10100000003000000030001) (B := 0x1000106060001090800018600090e) (R1 := 0x10100004003000000030001) (B1 := 0x1000106060001490800018600090e) ⟨3, by decide⟩ ⟨14, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_212_60) (branchNode_ok (R := 0x10100000003000000030001) (B := 0x1000106060001490800018600090e) (R1 := 0x11100000003000000030001) (B1 := 0x1000106160001490800018600090e) ⟨5, by decide⟩ ⟨4, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_212_61) (leafNode_ok raw_212_62))) (leafNode_ok raw_212_63)))) (leafNode_ok raw_212_64))))) (branchNode_ok (R := 0x100000001000000010001) (B := 0x10001060200010908000106020900) (R1 := 0x100000001000000010009) (B1 := 0x10001060200010908000106020908) ⟨0, by decide⟩ ⟨3, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_212_65) (branchNode_ok (R := 0x100000001000000010001) (B := 0x10001060200010908000106020908) (R1 := 0x100000001000000010005) (B1 := 0x1000106020001090800010602090c) ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_212_66) (branchNode_ok (R := 0x100000001000000010001) (B := 0x1000106020001090800010602090c) (R1 := 0x100000001000000050001) (B1 := 0x1000106020001090800010606090c) ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide +kernel) (by decide +kernel) (branchNode_ok (R := 0x100000001000000050001) (B := 0x1000106020001090800010602090c) (R1 := 0x1000000010000000d0001) (B1 := 0x100010602000109080001060a090c) ⟨1, by decide⟩ ⟨3, by decide⟩ (by decide +kernel) (by decide +kernel) (branchNode_ok (R := 0x1000000010000000d0001) (B := 0x1000106020001090800010602090c) (R1 := 0x1000000050000000d0001) (B1 := 0x1000106020001090c00010602090c) ⟨3, by decide⟩ ⟨2, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_212_67) (leafNode_ok raw_212_68)) (leafNode_ok raw_212_69)) (branchNode_ok (R := 0x100000001000000010001) (B := 0x1000106020001090800010606090c) (R1 := 0x100000001000000090001) (B1 := 0x100010602000109080001060e090c) ⟨1, by decide⟩ ⟨3, by decide⟩ (by decide +kernel) (by decide +kernel) (branchNode_ok (R := 0x100000001000000090001) (B := 0x1000106020001090800010606090c) (R1 := 0x10100000001000000090001) (B1 := 0x1000107020001090800010606090c) ⟨5, by decide⟩ ⟨8, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_212_70) (leafNode_ok raw_212_71)) (leafNode_ok raw_212_72))))))))))))))))

private def V1_216 : Nat := 0x115155500171577007735770000007f0075007f0000007500000075
private def VJ_216 : Nat := 0x115155500171777077737770000177f077f3f7f007f3f7f0f7f3f7f
private def IR_216 : Nat := 0x10001000000010001
private def IB_216 : Nat := 0x10001000100000000000100000000
private theorem meta_216 : checkColMeta 216 V1_216 VJ_216 IR_216 IB_216 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_216_0 : (checkPacked V1_216 VJ_216 8 128 255 255 254 0x30001000000010001 0x10001000100000000000100000000 (.mk 0 0 [0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_216_1 : (checkPacked V1_216 VJ_216 8 128 255 255 254 0x2010003000000090001 0x10001000100020000000100000000 (.mk 0 0 [0x730067005327006669006c0000630053006200524300170026252c00030e3723, 0x137200625200])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_216_2 : (checkPacked V1_216 VJ_216 8 128 255 255 254 0x10003000000090009 0x10001000102020000000100000000 (.mk 0 0 [0x521500640362006300530005540033007300570043173e000700262c002f2349, 0x2f004800003300003300130003000000000000000000000000160675006555, 0x620063053500261600257a00554559003717])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_216_3 : (checkPacked V1_216 VJ_216 8 128 255 255 254 0x10003000000090005 0x10001000102020000000100000008 (.mk 0 0 [0x356200645300720e7c002e0d2a240030002d2b000000530072006200051734, 0x62006453007300720000520072060020007a00780000000000007454006315, 0x4675540073620063000052000000000000350053525400731505000000520000, 0x6455155200530036])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_216_4 : (checkPacked V1_216 VJ_216 8 128 255 255 254 0x1000b000000090001 0x1000100010202000000010000000c (.mk 0 0 [0x681800005400635c006c0000007362006300520053432500000035152e002f, 0x52003348002600450007000052380000527c0000000015633300135800006208, 0x630000630072006249000053780000520c001000680048000000005313006200, 0x5462005253130073])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_216_5 : (checkPacked V1_216 VJ_216 8 128 255 255 254 0x1010003000000090001 0x1000100010202000800010000000c (.mk 0 0 [0x500646372380000000000000000284707000600274505002524230c08004020, 0x63002333520053002578004800350068004300277573240e000000, 0x1364630006560066626d00680054005200700030007d0d000574002d24000000, 0x2500155453005223160072000600272400000000000000000000, 0x5245002e002d2c3f00000000000000000062525323007b73242b00272a007200, 0x647323005354004300726300625c005800334652005a242a000013006200, 0x72330062001352005317000700050026004300000033002362000000000000, 0x240025004363230000130d0f540000135c000013790060007f72000000000000, 0x2505242300430000000000000000000000755500051500354513647300530065, 0x47006674000562006b23004e0d007b002700252b244300001300000000004500, 0x170007274e002d002e2a00005200000000630062000000000052004500530006, 0x52007600254600260006743d4735240d00000000005300520063136200730057, 0x6253000674630064005b5552005a290000000000000023136353006200, 0x6313620073333808000674000000635300620052050030003e00000000, 0x64535200546200637300005300523d003e003b3700060000000000, 0x635253136200730000000000000000620052530500250026173655730000, 0x134600000013620f0d0000626052005a2c0000000000333513627b0000000000, 0x6454730000006200000000533313002364360000000000000023536362006454, 0x547300230052620063533600551300333500000000000000746300536200, 0x13005256006b005b2936003824000000000000])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_216_6 : (checkPacked V1_216 VJ_216 8 128 255 255 254 0x10003000000090001 0x1000100010302000800010000000c (.mk 0 0 [0x2c00000000000000625224004546005300006300625600725900482c3f002f23, 0x64540053637200625200730900000000635300620052360026204e0048, 0x45002500057400727e00000063006252005300725010290d002d2479000000, 0x520054007362006300000517000f000000250005152700000000520054620063, 0x52000000005453006200520073740072000000000000453515002500056400, 0x522010006b005b2415000000000000000064735462006352005300005200, 0x57004600000000000000000000520062160006050007003500724745170046, 0x62005453005228])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_216_7 : (checkPacked V1_216 VJ_216 8 128 255 255 254 0x10003000000010001 0x10001000100020000000100080000 (.mk 0 0 [0x40005a0058000000007400526200640072734e5c002e4d2a2400302b4309000a, 0x5200000073005200531500000062000000620064007273005300006200524600, 0x5300670003003d006c00472700262c002f234400000052007362006300530000, 0x20400000130000130000000000000000650073006362004515743300135200, 0x5006463721800000000000000002847070046002745001505002524234c48, 0x633352005300032a002600252900680027241e000005700000, 0x521300036200742a00460700277524000000000000130300526200742b2405, 0x242b0027732a0072000000000000002574732300723600272400000000000000, 0x7a242a00000052230072006205002e002d2c1f00000000000053006200520023, 0x2600450600030000001362000000000000645400237333005300030013637200, 0x4f740000037c000003590080005f720000000000001300625200730063000700, 0x5500453500150533001364530065240025000363230000034d, 0x53001305007300256200742b2403000013000000000524230003000000, 0x7300526200640017000607361600260013740e00057a002d002e2a0000520000, 0x5300630013155400520076560026006662240000000000000000155400335300, 0x79007700082c1f002f2300000000001362742400005200000000000000000064, 0x530072006216002640000053440e00082c0000000053006200520000527c0072, 0x521050294d002d24590000000000000500457362640054520053490000005200, 0x25052700000000000005645473005262006300725e00000073006362005300, 0x4500351505647300636200520053000052000537004f00000015, 0x44350000000000736200630000520000520000000064006200535473005200, 0x5217001573007205370700060000524050007b006b24, 0x526200647300722800770006])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_216_8 : (checkPacked V1_216 VJ_216 8 128 255 255 254 0x10001000001010101 0x10001000100020002000100000000 (.mk 0 0 [0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_216_9 : (checkPacked V1_216 VJ_216 8 128 255 255 254 0x10001000008010101 0x10001000100020002000101000000 (.mk 0 0 [0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_216_10 : (checkPacked V1_216 VJ_216 8 128 255 255 254 0x10201000000010101 0x10001000100020002000109000000 (.mk 0 0 [0x6230002d245200000000000000007300226200635300522b0025295424000437, 0x226200645300000000632300220000000064637200627b2b5910000022560000, 0x240004220000630062000000530022720062000500740000000023001300, 0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_216_11 : (checkPacked V1_216 VJ_216 8 128 255 255 254 0x90001000000010101 0x10001000100020202000109000000 (.mk 0 0 [0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_216_12 : (checkPacked V1_216 VJ_216 8 128 255 255 254 0x10401000000010101 0x100010001000a0202000109000000 (.mk 0 0 [0x2423226200647467004800560004006800750017075200000052223d0047, 0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_216_13 : (checkPacked V1_216 VJ_216 8 128 255 255 254 0x2010009000000030105 0x100010001000a0602000109000000 (.mk 0 0 [0x74540e000000000000726264007354005200660036241d005f53473d18002f23, 0x58000000007200742400145400523f0000000000007214007300625275005500, 0x70026002553222a007d002e00000000006300725200622200000054240014, 0x2200620063007824050014530000005200000000005424001400520027, 0x3853000000000000000062006454007200735200280037360026002722002524, 0x5200000000000000722400526362000513001d006a00796400692a004e1800, 0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_216_14 : (checkPacked V1_216 VJ_216 8 128 255 255 254 0x2010009000004030101 0x100010001000a0602000109000004 (.mk 0 0 [0x53004322235275005474007e002d72007b0055735b243c003747, 0x5b00252b400000000000006200520026005422002573242b0035200000000000, 0x627322235200000000000000740053620052006400600030007e72007b73002f, 0x2000773300000000000000000000650055450025000574530054002400637200, 0x52221f002f5b002e2c0000000000000000620053230052150005222a00267329, 0x22000e000d230000000000007263006200522200000000000063532300627200, 0x7443006473526200635300600030002d24002f002e0077, 0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_216_15 : (checkPacked V1_216 VJ_216 8 128 255 255 254 0x2010009000000030101 0x100010001000a060200010d000004 (.mk 0 0 [0x25003800275400000000002462006323225e580000000052232268002e2a0e18, 0x720074006d0038002d6a7a000062006300000000000072240063620033352200, 0x8007c006c005c7a006800000023007200220000000000000063525323220024, 0x605b4000770000000000620052290028160026223743000000006300065900, 0x14220000000000000000002200147300262a0f480007007e1700790078720074, 0x2d2a000000000000001554240014332200237268380000000000260016060005, 0x4500050074137263620054532400255823004800260052220015001400, 0x52231d3c000000005300130062005272007464006c00460000000000000000, 0x6252300000522f00252b00000000000000000074005462641372630066002524, 0x520000000000540022240014531329002e002d2c7b00000053007200, 0x6c35005a2a00523722000024001400522e2c00000000000014720073532313, 0x145400522b00000000620000000000000033002313537200736300626429007c, 0x6400235300542a004600000000000000000024006372736200533323001300, 0x22520055004513163524001400000000000000001500050074137200526362, 0x54536200520055457323221f05000000000000000053230062, 0x22002d00272a16000000000053007200620052001322240043001400262a1500, 0x3346000000000000000000000052535500650025732300337200742400140026, 0x5923292a007600262200005200000052000000620064222b5000480030002629, 0x252b00431f22002e00282c0c0000000000000000000000645400147362535200, 0x53007200620052000000000000533313002300526300624e0047003e00673700, 0x43220000000000000000005323430013005473007262246400690052000000, 0x2e2300300000530072006200522d2b00000000006353007200620052002337, 0x260025220000000000000000006300437200622937002600242c227b00732a, 0x24162200000000000000003500147363430013002800690058005200592936, 0x3500250015645414137200430033236300620052])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_216_16 : (checkPacked V1_216 VJ_216 8 128 255 255 254 0x2010001000000030101 0x100010001000a060a000109000000 (.mk 0 0 [0x542463005323006266005600260004522220007e003e004700453537, 0x645463005372006224000423522200000000])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_216_17 : (checkPacked V1_216 VJ_216 8 128 255 255 254 0x2010001000000010101 0x100010001000a0602000109020000 (.mk 0 0 [0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_216_18 : (checkPacked V1_216 VJ_216 8 128 255 255 254 0x10001000000010101 0x100010001020a0602000109000000 (.mk 0 0 [0x56463006252350025233647530059005800575404, 0x62605247000000000073620063532300130072563457005c22002f2c3e12, 0x240014230013000000620063530013002e005b29000000532300133d36, 0x252b0026520000000000000074647214002400736200632300001300720062, 0x24001400000000136200000000000000540053002400732374001400132a, 0x73534f00300059006729002f005c2a2c373400000000000062230052164722, 0x72640024230013005200000014720073000000005253630062000000520014, 0x54240014531372005262004563006500730069005900672200000000620063, 0x634d52000000000053720062007323524e002e005c222c1e0000000000000000, 0x7253005414630062160025230000000000000000001553052374005464736200, 0x5300521614223000000000521322252b000000000000000000000064, 0x6252225515000000230013225600000000635300720062523810180500, 0x525706231f002d002e005c2c2200000000000062520014220000005323001300, 0x52001314007c006c00262a00000000000000000024005300146372006200732a, 0x63545347002735573652005b0079006900591524001400005200005200740000, 0x5541362007463006424520000001362005200000000000000000000000046, 0x7f00005200006200000000006200522300132947540030223f00000000000000, 0x5423001352000000000000000500646372006200745224230013002d00252b00, 0x5222000000000000005363720062245222050000000000000063720062007453, 0x63720062240053])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_216_19 : (checkPacked V1_216 VJ_216 8 128 255 255 254 0x2010201000000010001 0x10001000100020002000100000100 (.mk 0 0 [0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_216_20 : (checkPacked V1_216 VJ_216 8 128 255 255 254 0x2010001000001010001 0x10001000100020202000100000100 (.mk 0 0 [0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_216_21 : (checkPacked V1_216 VJ_216 8 128 255 255 254 0x2010001000008010001 0x10001000100020202000101000100 (.mk 0 0 [0x660006160063720062730007006500050055002554242352223e, 0x6300537323522200000000])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_216_22 : (checkPacked V1_216 VJ_216 8 128 255 255 254 0x2010401000000010001 0x10001000100020202000109000100 (.mk 0 0 [0x72006224746700480056000200680075001707000452000000522200023d0047, 0x732263005323])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_216_23 : (checkPacked V1_216 VJ_216 8 128 255 255 254 0x2010001000000030005 0x10001000100020602000109000100 (.mk 0 0 [0x5200470056007f59004d3d002d7c005c4b007400732c00000207180037002f23, 0x6300625215360035531300720000002200020000000000000000530200220062, 0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_216_24 : (checkPacked V1_216 VJ_216 8 128 255 255 254 0x2010001000004030001 0x10001000100020602000109000104 (.mk 0 0 [0x6200635323522200023e000000000000006200335224002500052223350839, 0x530033236500457300625222002724160015350060003f00480000000000, 0x63005372006252220002732300000000000000])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_216_25 : (checkPacked V1_216 VJ_216 8 128 255 255 254 0x2010001000000030003 0x1000100010002060200010d000104 (.mk 0 0 [0x652252b0000000000000062003515004333520000523e0000006252252b3904, 0x5852240000000000620052530046131600333000000000645300540008006500, 0x533345002700460000005300330035230800000000625453130000626000, 0x5352006216640063151300262a00330f2c000600001500432e230000620000, 0x5645400536300625215130073180035002600242300000000000000000000, 0x4525])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_216_26 : (checkPacked V1_216 VJ_216 8 128 255 255 254 0x2010001000080030001 0x1000100010002060200010d000106 (.mk 0 0 [0x47002622600000000000000033721322002300520046004354560066700d08, 0x5500747300720000000000000000000064730063623300435300132372007437, 0x135552221d005a00162a0027243600603d000000004300130023220024003300, 0x1737400000005222000000000000000000000062003337006600260025732300, 0x13174e0e000000000000000000723363006252230013002800270026222a00, 0x626000000000006300533300132300225200625e370000000000625222003323, 0x3300747300728000000000000000142213720073004333630062005604520000, 0x1372630062001553235222000000000063003323007262220000000000625300, 0x52470030002622002e2a374300000000252322000000000000000000006454, 0x746253230033730072007000000000006253522304000000005323626000, 0xc0068223435003000252b0000000000265323223c0000005222000000000000, 0x53330023130072005262006563667a000000002300521473780f, 0x4000000000052006955005a5400592300460000005222000000006200520000, 0x6300745323223c005f00000000000072631353006200520024230046001500, 0x2600252934000000000022727700077800480037006747004017000000000062, 0x2224001453522300262a00000000000000230022620072520053730074006700, 0x7200620074])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_216_27 : (checkPacked V1_216 VJ_216 8 128 255 255 254 0x2010001000000030001 0x1000100010002060200018d000106 (.mk 0 0 [0x14007e003637180000000000000063007200620052223500152c007716733343, 0x6252240000000000000000001500726473630053006200565224000400252322, 0x4500350025342200240004230000000000000000000053650500252322547300, 0x2e002f2314340000000000000000000053520055000500160006720074730015, 0x2a00282c13373800000000000000005213176645050065002563006247000022, 0x6700072200000000005352220000000000007200526300622253005a290026, 0xe2900262a371300005200000000000000530072005262692c000b0028007757, 0x5200002200000000520000000052220015452c3d160000523000005255005f53, 0x2253005400084600262a001500565a4f00504852000000005253220000220000, 0x73000000530062002200000000000000000000003500257205740064630062, 0x6229177a002622000000005322523e00500e000b0007000000000015057472, 0x133d000000000073520053633300720062000000000052000000007252005363, 0x530062523300000000000063006233350005005500525c53000062592a, 0x720052627f002f007a006a005a24006f2c2a1f00000000631300725200620000, 0x2205007a006a005a29002f1d2c2a1e0000000000230072006200522200000000, 0x74005b2a002724230030002d00252b0000000000005222000000000023620052, 0x15162322000000004533000500247400000000000000520015050700467300, 0x400180053006e001d005938555422005a2a002e2c363e0000000000003505, 0x3f36000000000400530052000000005414000400535200000000000072005214, 0x74530058006a2c0016002e552a00273800006225522b00600030002d542400, 0x52240026002d00300025222b0000000052000000000000000000000062226857, 0x6254])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_216_28 : (checkPacked V1_216 VJ_216 8 128 255 255 254 0x2010001000000010001 0x10001000100020602000109020100 (.mk 0 0 [0x630053720062730007007600260065000500550025542423522215, 0x7300636200450065050025235452242200000000])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_216_29 : (checkPacked V1_216 VJ_216 8 128 255 255 254 0x10001000000010005 0x10001000102020002000100000100 (.mk 0 0 [0x747265006254520045002500152405350057460055530012, 0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_216_30 : (checkPacked V1_216 VJ_216 8 128 255 255 254 0x10009000000010001 0x10001000102020002000100000104 (.mk 0 0 [0x26730c00000000522200027306180000005206007500054d002f2314001c0019, 0x6c005c2a007e2c790000000000000005006254630022520053006417000700, 0x28220002000000000063520053007200620000000052640200002200027b007a, 0x63006252370007004600250000000000620063653700757329000052, 0x525413170057530007005645000d2b000062590000524f00000062521f000052, 0x6353007200620052160005000052000000006200630072520000000000006215, 0x365d5400000000355453591210004f0025290007002622170000000000005413, 0x52002824000000000000620063730072522b244d000000005300720062003524, 0x470067462c0026004f0030220000000000006252000000000000620063007206, 0x620063530072120052002524000000000000350015546352006200, 0x12])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_216_31 : (checkPacked V1_216 VJ_216 8 128 255 255 254 0x10101000000010001 0x1000100010202000a000100000104 (.mk 0 0 [0x73532200001200025f0000001300621200025a0015521e000a241a35001c0019, 0x5230222b54000000000000000000000064006313020012620045002700655400, 0x52002400720056005362000000522475006500005248000052250000625d0000, 0x5e006e001e0058002616002f00281552223e0000005200000200000000230013, 0x260600027e000002580000000000007304532300131200026e000000620053, 0x13002600056200560075480600185400530000000000531272006200180005, 0x773600254723001360520000522f221200000000000000000000630073120002, 0x732b0050002e06007653230013560000000000000000046372006200071700, 0x24142c0072533000000000006300720062000000000015000524000414620072, 0x7300745400530072690000130062794000201400000000000054000463006200, 0xa240000000062732300130000001300500000626763000000000005000464, 0x7500050062740064542300130053002800270026007963006900163600252b, 0x25520000000023001324620063005500000000000000000000000066460655, 0x736200630002006600162b])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_216_32 : (checkPacked V1_216 VJ_216 8 128 255 255 254 0x10001000002010001 0x1000100010202010a000100000104 (.mk 0 0 [0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_216_33 : (checkPacked V1_216 VJ_216 8 128 255 255 254 0x10001000004010001 0x1000100010202010a000102000104 (.mk 0 0 [0x63005372006273005500252352240000000062007323523522003d0037, 0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_216_34 : (checkPacked V1_216 VJ_216 8 128 255 255 254 0x10801000000010001 0x1000100010202010a000106000104 (.mk 0 0 [0x53005424620075000400732300722c006800285222000235, 0x220002001552])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_216_35 : (checkPacked V1_216 VJ_216 8 128 255 255 254 0x4010001000000010001 0x1000100010202090a000106000104 (.mk 0 0 [0x120002220038000700365900670056003016002f002e3d23002d2452143e, 0x27005600260075542422000000000000000000636200645354000200000200, 0x2800670027542422371900000000000000007252006200742a00252900580028, 0x720062640063001454235222000000000000520073002523001300, 0x500720073351500252300130055000062227c590030002d00562452123f0000, 0x2400042200020000620000630072006200020000220002000000000000024500, 0x5b2b00000230002f230013002d24007f00000000000054240004235222000000, 0x6222001216007300154563006a07006700656e0000027d0000127b007e006b00, 0x1700260072120002365400000000005262220002120000000000000000725200, 0x6252120002364535002554230013000000000000000000250015050062007352, 0x63007200])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_216_36 : (checkPacked V1_216 VJ_216 8 128 255 255 254 0x10201000000010001 0x1000100010602090a000106000104 (.mk 0 0 [0x54006343002300522200270053730028720062242c007e007d7415441c, 0x1500252452230030007e33002f004e22003b0008471700371800000000000000, 0x542400045273230000520000000000002700070026000654, 0x24000433007e00050000000000000000006472006273542400042352223e1400, 0x64535422002724000423520000000000000000007362006353002523225452, 0x6354245323523b00351544190000000000006273235222000000000000000062, 0x72522a0030002d007a2402002f00006200524322000000000000002200, 0x22023e0500000000000000000073007464330023005363720062522400000052, 0x620075222a23523b1316000000000000000000007464005424526200635323, 0x2535223002900555b22002f002e2c0000000000000000000074006463532472, 0x25222374240000000000235202000000000063007223025300620000000000, 0x3700000000000000000000000000635200531700760045460036002672006273, 0x3500000000000000000063020072006200270004001746055200260028542422, 0x62242a0b00000000005372006273231f520000025a0060540030002f22153e00, 0x63002362000000002300136300720062240000000000002300136302007200, 0x22700070026002836005624000452220000000200000073, 0x54220027232420520000000000000062025224000423221800005233007e3743, 0x224000452003d00000000005323006222000002000000000000006202006453, 0x2e002d00272400042c000002674937000000000000005422002d1d00180800, 0x5452220000000000000000000013002200120263620064002353005a2a2b52, 0x523e0000000000000000000035050015230013220200122b3854240004000000, 0x530002231200130000000073620063530002001300720054220000022f002e2c, 0x63130200126222000002002200540000000000006372006273000600, 0x530072000024000400130029004800562c002f002522000236522b0000, 0x62000062])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_216_37 : (checkPacked V1_216 VJ_216 8 128 255 255 254 0x10001000000010001 0x10001000106020b0a000106000104 (.mk 0 0 [0x25001524735323720062640063540004522200023549, 0x6473620072532352000200000052220002170060002d54240004003f007500, 0x0])).1 = true := by decide +kernel
private theorem cert_216 : NodeRefuted V1_216 VJ_216 IR_216 IB_216 :=
  (branchNode_ok (R := IR_216) (B := IB_216) (R1 := 0x30001000000010001) (B1 := 0x10001000100020000000100000000) ⟨4, by decide⟩ ⟨1, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_216_0) (branchNode_ok (R := 0x10001000000010001) (B := 0x10001000100020000000100000000) (R1 := 0x10003000000010001) (B1 := 0x10001000100020002000100000000) ⟨3, by decide⟩ ⟨1, by decide⟩ (by decide +kernel) (by decide +kernel) (branchNode_ok (R := 0x10003000000010001) (B := 0x10001000100020000000100000000) (R1 := 0x10003000000090001) (B1 := 0x10001000100020000000100080000) ⟨1, by decide⟩ ⟨3, by decide⟩ (by decide +kernel) (by decide +kernel) (branchNode_ok (R := 0x10003000000090001) (B := 0x10001000100020000000100000000) (R1 := 0x2010003000000090001) (B1 := 0x10001000102020000000100000000) ⟨4, by decide⟩ ⟨9, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_216_1) (branchNode_ok (R := 0x10003000000090001) (B := 0x10001000102020000000100000000) (R1 := 0x10003000000090009) (B1 := 0x10001000102020000000100000008) ⟨0, by decide⟩ ⟨3, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_216_2) (branchNode_ok (R := 0x10003000000090001) (B := 0x10001000102020000000100000008) (R1 := 0x10003000000090005) (B1 := 0x1000100010202000000010000000c) ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_216_3) (branchNode_ok (R := 0x10003000000090001) (B := 0x1000100010202000000010000000c) (R1 := 0x1000b000000090001) (B1 := 0x1000100010202000800010000000c) ⟨3, by decide⟩ ⟨3, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_216_4) (branchNode_ok (R := 0x10003000000090001) (B := 0x1000100010202000800010000000c) (R1 := 0x1010003000000090001) (B1 := 0x1000100010302000800010000000c) ⟨4, by decide⟩ ⟨8, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_216_5) (leafNode_ok raw_216_6)))))) (leafNode_ok raw_216_7)) (branchNode_ok (R := 0x10001000000010001) (B := 0x10001000100020002000100000000) (R1 := 0x10001000000010101) (B1 := 0x10001000100020002000100000100) ⟨0, by decide⟩ ⟨8, by decide⟩ (by decide +kernel) (by decide +kernel) (branchNode_ok (R := 0x10001000000010101) (B := 0x10001000100020002000100000000) (R1 := 0x10001000001010101) (B1 := 0x10001000100020002000101000000) ⟨1, by decide⟩ ⟨8, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_216_8) (branchNode_ok (R := 0x10001000000010101) (B := 0x10001000100020002000101000000) (R1 := 0x10001000008010101) (B1 := 0x10001000100020002000109000000) ⟨1, by decide⟩ ⟨11, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_216_9) (branchNode_ok (R := 0x10001000000010101) (B := 0x10001000100020002000109000000) (R1 := 0x10201000000010101) (B1 := 0x10001000100020202000109000000) ⟨3, by decide⟩ ⟨9, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_216_10) (branchNode_ok (R := 0x10001000000010101) (B := 0x10001000100020202000109000000) (R1 := 0x90001000000010101) (B1 := 0x100010001000a0202000109000000) ⟨4, by decide⟩ ⟨3, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_216_11) (branchNode_ok (R := 0x10001000000010101) (B := 0x100010001000a0202000109000000) (R1 := 0x10401000000010101) (B1 := 0x100010001000a0602000109000000) ⟨3, by decide⟩ ⟨10, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_216_12) (branchNode_ok (R := 0x10001000000010101) (B := 0x100010001000a0602000109000000) (R1 := 0x2010001000000010101) (B1 := 0x100010001020a0602000109000000) ⟨4, by decide⟩ ⟨9, by decide⟩ (by decide +kernel) (by decide +kernel) (branchNode_ok (R := 0x2010001000000010101) (B := 0x100010001000a0602000109000000) (R1 := 0x2010001000000030101) (B1 := 0x100010001000a0602000109020000) ⟨1, by decide⟩ ⟨1, by decide⟩ (by decide +kernel) (by decide +kernel) (branchNode_ok (R := 0x2010001000000030101) (B := 0x100010001000a0602000109000000) (R1 := 0x2010009000000030101) (B1 := 0x100010001000a060a000109000000) ⟨3, by decide⟩ ⟨3, by decide⟩ (by decide +kernel) (by decide +kernel) (branchNode_ok (R := 0x2010009000000030101) (B := 0x100010001000a0602000109000000) (R1 := 0x2010009000000030105) (B1 := 0x100010001000a0602000109000004) ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_216_13) (branchNode_ok (R := 0x2010009000000030101) (B := 0x100010001000a0602000109000004) (R1 := 0x2010009000004030101) (B1 := 0x100010001000a060200010d000004) ⟨1, by decide⟩ ⟨10, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_216_14) (leafNode_ok raw_216_15))) (leafNode_ok raw_216_16)) (leafNode_ok raw_216_17)) (leafNode_ok raw_216_18))))))) (branchNode_ok (R := 0x10001000000010001) (B := 0x10001000100020002000100000100) (R1 := 0x2010001000000010001) (B1 := 0x10001000102020002000100000100) ⟨4, by decide⟩ ⟨9, by decide⟩ (by decide +kernel) (by decide +kernel) (branchNode_ok (R := 0x2010001000000010001) (B := 0x10001000100020002000100000100) (R1 := 0x2010201000000010001) (B1 := 0x10001000100020202000100000100) ⟨3, by decide⟩ ⟨9, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_216_19) (branchNode_ok (R := 0x2010001000000010001) (B := 0x10001000100020202000100000100) (R1 := 0x2010001000001010001) (B1 := 0x10001000100020202000101000100) ⟨1, by decide⟩ ⟨8, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_216_20) (branchNode_ok (R := 0x2010001000000010001) (B := 0x10001000100020202000101000100) (R1 := 0x2010001000008010001) (B1 := 0x10001000100020202000109000100) ⟨1, by decide⟩ ⟨11, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_216_21) (branchNode_ok (R := 0x2010001000000010001) (B := 0x10001000100020202000109000100) (R1 := 0x2010401000000010001) (B1 := 0x10001000100020602000109000100) ⟨3, by decide⟩ ⟨10, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_216_22) (branchNode_ok (R := 0x2010001000000010001) (B := 0x10001000100020602000109000100) (R1 := 0x2010001000000030001) (B1 := 0x10001000100020602000109020100) ⟨1, by decide⟩ ⟨1, by decide⟩ (by decide +kernel) (by decide +kernel) (branchNode_ok (R := 0x2010001000000030001) (B := 0x10001000100020602000109000100) (R1 := 0x2010001000000030005) (B1 := 0x10001000100020602000109000104) ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_216_23) (branchNode_ok (R := 0x2010001000000030001) (B := 0x10001000100020602000109000104) (R1 := 0x2010001000004030001) (B1 := 0x1000100010002060200010d000104) ⟨1, by decide⟩ ⟨10, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_216_24) (branchNode_ok (R := 0x2010001000000030001) (B := 0x1000100010002060200010d000104) (R1 := 0x2010001000000030003) (B1 := 0x1000100010002060200010d000106) ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_216_25) (branchNode_ok (R := 0x2010001000000030001) (B := 0x1000100010002060200010d000106) (R1 := 0x2010001000080030001) (B1 := 0x1000100010002060200018d000106) ⟨1, by decide⟩ ⟨15, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_216_26) (leafNode_ok raw_216_27))))) (leafNode_ok raw_216_28)))))) (branchNode_ok (R := 0x10001000000010001) (B := 0x10001000102020002000100000100) (R1 := 0x10001000000010005) (B1 := 0x10001000102020002000100000104) ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_216_29) (branchNode_ok (R := 0x10001000000010001) (B := 0x10001000102020002000100000104) (R1 := 0x10009000000010001) (B1 := 0x1000100010202000a000100000104) ⟨3, by decide⟩ ⟨3, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_216_30) (branchNode_ok (R := 0x10001000000010001) (B := 0x1000100010202000a000100000104) (R1 := 0x10101000000010001) (B1 := 0x1000100010202010a000100000104) ⟨3, by decide⟩ ⟨8, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_216_31) (branchNode_ok (R := 0x10001000000010001) (B := 0x1000100010202010a000100000104) (R1 := 0x10001000002010001) (B1 := 0x1000100010202010a000102000104) ⟨1, by decide⟩ ⟨9, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_216_32) (branchNode_ok (R := 0x10001000000010001) (B := 0x1000100010202010a000102000104) (R1 := 0x10001000004010001) (B1 := 0x1000100010202010a000106000104) ⟨1, by decide⟩ ⟨10, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_216_33) (branchNode_ok (R := 0x10001000000010001) (B := 0x1000100010202010a000106000104) (R1 := 0x10801000000010001) (B1 := 0x1000100010202090a000106000104) ⟨3, by decide⟩ ⟨11, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_216_34) (branchNode_ok (R := 0x10001000000010001) (B := 0x1000100010202090a000106000104) (R1 := 0x4010001000000010001) (B1 := 0x1000100010602090a000106000104) ⟨4, by decide⟩ ⟨10, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_216_35) (branchNode_ok (R := 0x10001000000010001) (B := 0x1000100010602090a000106000104) (R1 := 0x10201000000010001) (B1 := 0x10001000106020b0a000106000104) ⟨3, by decide⟩ ⟨9, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_216_36) (leafNode_ok raw_216_37)))))))))))))

private def V1_228 : Nat := 0x110555175700771511177f377f000000000f775511000000001f775511
private def VJ_228 : Nat := 0x110555175700773777177f377f00053f7f0f7f7f7f037f3fff1f7f7fff
private def IR_228 : Nat := 0x100000000000100010001
private def IB_228 : Nat := 0x10001000000010001000000000000
private theorem meta_228 : checkColMeta 228 V1_228 VJ_228 IR_228 IB_228 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_228_0 : (checkPacked V1_228 VJ_228 8 128 255 255 254 0x100000000000302010003 0x10001000000010001000000000000 (.mk 0 0 [0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_228_1 : (checkPacked V1_228 VJ_228 8 128 255 255 254 0x100000000020102010003 0x10001000000010001000200000000 (.mk 0 0 [0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_228_2 : (checkPacked V1_228 VJ_228 8 128 255 255 254 0x100000000080102410003 0x10001000000010001020200000000 (.mk 0 0 [0x43423312003272740067340503650080007f00757900472b, 0x43006900760067202f002d741b007f00277353060800000000000000423462, 0x3e3b004836003538000000000000354233003215000000000000003300321242, 0x250005244303004200000000000043420067002624030013450005, 0x44450005000000000000001228003557003b007a03273400133a000733420000, 0x4d4a550000000000000015001200133424623200443345430000000000120034, 0x136200320000000000652500150005350327006a0000000000250324003233, 0x360000322d030000000000001200350015036234330032290000000000330312, 0x300001200000000000000653532001500050044340000000073006300136212, 0x360012002675006343654562420055000525340035001533320038003a247f7c, 0x36003500262500483433003a00387a2400077400000000000000000000000000, 0x12003473420043550062690000326772000000000000000000624232001237, 0x7200050076003800273300000000430033004232004500126200000000000032, 0x69006765004524000000000000000000004342004462006365007532733400, 0x721242004a002d006b006900677c002773000000000000430042001232003307, 0x4234320f18007826291b00000000000000000000004434330024430053636200, 0x2473127a006279680077740076000000000000000076560046003655430033, 0x3463007242004300323300620000000000000000000000644200443234, 0x76790078000000000000007362006343003300724232001200780068360f0000, 0x7800000000000000000000430300723400534200353300655500626674006400, 0x767900000000000000000074006472426300623243004834330f180000126d00, 0x7b00757900001200000000000000000043420734003505007500770674006400, 0x30000000000000042320033001363050003002500770062667400767c0020, 0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_228_3 : (checkPacked V1_228 VJ_228 8 128 255 255 254 0x500000000080102010003 0x10001000000010001020200400000 (.mk 0 0 [0x69790000004232370612260000000000244200337200620032127e007f7308, 0x43004200240033006200000000003300326200420063006a780068004400676e, 0x550045050044003400240062423300387435002700000044, 0x656e007d006c00627c0078730000000000000034621233004200350500640063, 0x44344233720032550500])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_228_4 : (checkPacked V1_228 VJ_228 8 128 255 255 254 0x1000000000c0102010003 0x10001000400010001020200400000 (.mk 0 0 [0x15000000000034434212380000630072006200123e003f3c1d007f004700372f, 0x7900053300403900000000000000000005640044344312330072004232003a00, 0x36200630072434244280015250000624f390036321600000000000034320075, 0x680d287c00000000000344000000000000000000003500057400640034730033, 0x4200000000004300126200427332003a00383c003700000063006212007200, 0x63120032723334030044430042000000624236000e3900, 0x740300337334007232])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_228_5 : (checkPacked V1_228 VJ_228 8 128 255 255 254 0x100000000088102010003 0x10001000400010001060200400000 (.mk 0 0 [0x36127679000000000000053433003239000d7c00781f290000430042371b03, 0x167400243200330015550500750025731247000000420033, 0x430500250062730016640069667c1200000000004200430035122533003a80, 0x6432000000004200320539000000320000000000000015320033002463007242, 0x763400363900383c7900780000000000000000347342004300720033056300, 0x5505001562321279006a003a677f7c0000001200000000000032004248740064, 0x33001262320000000000000000000034002400634243003313004600160600, 0x430042371d08000000000000330032720645004342005500446c00000000, 0x4313123200330062180000000000420012730013003524003433003200480018, 0x43001342123600470040390000006242004334000000000000634200, 0x62660000000000004300121300330042323c0000000013006212430072004235, 0x47003474006e0600000000000000007300127555420043050015006500136300, 0x60055137f007e7c122900000000003212003362000000001200130072323c00, 0x7200437300130006420044637000000000320044004342736c00000000150005, 0x32003300420834731f6300003262000032676f000000000000323300, 0x15006745000000004300724200447300000000001300724200446673008000, 0x4200360038060068000000000000000043320033007242004400383463550035, 0x7773007a00676f007e006e7c3200006200000000000033130062324400454300, 0x3442004300636200720033000000000000000000625574050072340033, 0x120000000073007212630068000000000034736200633216007e7c0000])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_228_6 : (checkPacked V1_228 VJ_228 8 128 255 255 254 0x100000000080102010003 0x10001000400010001068200400000 (.mk 0 0 [0x630072006232002500133600160035334700000000624200450025433703, 0x2700000000000000004243001300262500053900651500354a00482738000000, 0x32250080007f007e004d0027731b290000000000006233000500360045353a, 0x6300557e007f7c00000000000000357463006424330034000000000034633312, 0x43334200373a00480038270000000000004212003200443a6800480038, 0x4200000000000072006242003200733355004543004400676f004e0038050000, 0x1333120032000000000042004300370065550035743300340000000033623200, 0x44007262006379006900676e7c006c007e1f007f730000327d000000004200, 0x4362004200003200000000000043])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_228_7 : (checkPacked V1_228 VJ_228 8 128 255 255 254 0x100000000000102010043 0x100010000000100010a0200000000 (.mk 0 0 [0x35006433003400000000346200123300420032250080004d24730853, 0x320037740e007e2e000000000000000600650025000500440062423315347300, 0x63747c0069730f00000000000000000000337200624258003b0044343c730078, 0x23001244004303690000000023030012620042003276000d7900000000003200, 0x35736200630033001232234574007547000000004223353703000000003200, 0x56005500786672000000420033321d0080004600360618000000000000000055, 0x3300000000007200730042623200123400360065000012003500000000000032, 0x333473007d7c00000033230032200d0600000000000000432342346300123200, 0x4408057900000062430072004237241d000000000000000043007242004412, 0x7600000000000000000023007242120045746300642534000343003200350046, 0x453500330003004232002573007262670077667463006400, 0x3463330023320042003878004400280800000000320012002363030000, 0x391e000033004200327608207900000000004244150035730072370000000000, 0x62003242004305007a00750000000000350072250005430042005000470040, 0x324200437b6f000000000000726200123200380067736a0047000000000072, 0x23330042003200001200420032005500670047000000000033120023720062, 0x620033430042120036005532003a0018080017037f207c000000004312, 0x730023630072420043150500620300676600003300327e006900807900000000, 0x6200123242004400330015740064632305240000000000000000003312320034, 0x12340033001505632400000000000000000000000000653500430045553400, 0x6332003300622f006503007f0046150000000000000000007200624232750065, 0x2400430033237200737532005500351f0000000000734200430023, 0x42233200337363006200000000423300327200])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_228_8 : (checkPacked V1_228 VJ_228 8 128 255 255 254 0x100000000000102010003 0x100010000000100010a0200000040 (.mk 0 0 [0x62003230001000000024627800000000003332743400247a007f7c03150526, 0x66007534002412002300000000000032237400642472001200000000423372, 0x72120024747c0065730000000000000000003700650045323342004355730072, 0x420043333253007700000000000000000044630023430053006200423400, 0x647362006300066500550023034200454334320012003308350000, 0x665004272433403003332002363740012007600640000000000, 0x6200322300530800000000004212336200328079000000000023034200000000, 0x1500640000000000000075002505006566746300640076003533000000720012, 0x6300534300030072004232002300360025056574007500])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_228_9 : (checkPacked V1_228 VJ_228 8 128 255 255 254 0x100000000020100030003 0x10001000000010001000002000000 (.mk 0 0 [0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_228_10 : (checkPacked V1_228 VJ_228 8 128 255 255 254 0x10000000002410c010003 0x10001000000010001000002020000 (.mk 0 0 [0x644500250074730063220035150005623332344f030077, 0x32220034071e0000624d440000000022330032004800787300630038007a0800, 0x22007447360025003242003700353300383400000000000005736200634200, 0x72000000003400220063623200420000000062050025340000000000000062, 0x3473])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_228_11 : (checkPacked V1_228 VJ_228 8 128 255 255 254 0x100000000024108010083 0x10001000000010001000006020000 (.mk 0 0 [0x364400353800000000330000220000003222632b007f7a006a00770017735306, 0x430300236372006200220073754200674500050000623c003a15, 0x3400430000000000002343220014440074343a005000074200000000000300, 0x6572002255000525003514733233002303006362003667000744464e43000022, 0x33220023036232000535001534000000000000000000000000, 0x223332340036460000002234003247000033003200624d00074400002200, 0x7644500000000000000000005140300230015640063733362324f3400000000, 0x6200000000000000000000755500650035740014001563330372006232007300, 0x73222332330300636267000746000000000035633300, 0x421e007900151900470037070000000044730063430072004270006a007d7a03, 0x42002275007f00670017000000000563007262000000320022000022003300, 0x63327243440045006900580048003800256500000000000032003444433362, 0x420075630022006a3272007700177300000000000000007300336200420022, 0x64053443330036654462])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_228_12 : (checkPacked V1_228 VJ_228 8 128 255 255 254 0x100000000024108010003 0x10001000000010001000006020080 (.mk 0 0 [0x73620063007200660014760025006800700040007f34003f7b0f2216192b, 0x63004353000333553406723267050062007700782d003000000000, 0x44004200063600485725000000000063720062007444433d34000000000000, 0x7928007505006400777372007d006d00483200000000000000004500534332, 0x4700450037006555007573007276360f00000000000000000033004362004203, 0x326333030078680064670077006d004800000000000000000033006222420043, 0x634200220043330062327072006d007f007573007d0048000000000000000062, 0x7a00775300300000000000000000000000000065004505001555340035006444, 0x77003505000000330000000000000033004400637372006232743407005e007c, 0x65643300236372006200755544734300450014323400367a2800, 0x75640074003800763472006232007d7b0000326c004f1f0000000000000000, 0x4300320072330000000000344333002363000000000000000000330300232563, 0x4200])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_228_13 : (checkPacked V1_228 VJ_228 8 128 255 255 254 0x500000000020108010003 0x10001000000010001004002020000 (.mk 0 0 [0x6600630042003600170000327f067a221600000000337200623200427d7308, 0x4434001433720062320075350017000000000044720062320034330047, 0x3300624200322205003700640063000000003344004300000000, 0x42003200000044730063004300622e0040390000004473006300430062373326, 0x3200330042004434730500370048000000000073006300430062])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_228_14 : (checkPacked V1_228 VJ_228 8 128 255 255 254 0x10000000002010c010003 0x10001000400010001004002020000 (.mk 0 0 [0x642500054462347300634233220032003e3c00000033220032472d004f00371f, 0x624442003f33004039000000330042220032000000000000000000007400, 0x3632260000000032000000000000006300720062320022262500051500354c, 0x76000000000000004300330300636258004a0049004800651842002500441539, 0x797a000000000000000000624300720003004233004900550500480006460800, 0x220034000000000000736200634203220000000000227218343200000042323a, 0x34630043003300420038320047003600000032])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_228_15 : (checkPacked V1_228 VJ_228 8 128 255 255 254 0x100000000020108010003 0x10001000400010001004006020000 (.mk 0 0 [0x42327f00000000000023220033002500056500556300620047003632757b0318, 0x14006200430532722d000043372b1f0000000000000044630033002322437400, 0x7362006333003865430036322000000000000000004473420022, 0x33220032002547004400383c00000000000063720062007343232237060000, 0x4700377600260000000000006500346372006232000000003322420043000000, 0x733463437d7a221900000000000072006232002500780070002f691f003a00, 0x236c00000000000000002523004405006500157334740047437f637200000000, 0x2343323400002300000000000000004443750015550065057368000023780000, 0x430000000045001500740023330034004363006b651f720500000000006200, 0x3463320033006223434400450025007700662600000000002374433400, 0x26000000000000000000444300423406006574727a006e004832000000000000, 0x620047163272007e2f00767a00000000000000634272733900480044003632, 0x6200221928050048260006004500470066001546370300000000000000002263, 0x4200630072007514430023280046001615000525003544000000000000007200, 0x3a0019001615000539452500006235003f3800000000000000000073002262, 0x3226001600353300003246420000000000000000430023007200222800797a, 0x234d000000330023324e000000000000000000002514153473002363006222, 0x7d0017732b190000000000000000552522003514150005003433002332000033, 0x354344630062220032003433000000000063433533003416007f00, 0x500000000000000004222003206050025472e003d004400373a003817000000, 0x73630033720062001532003423430042000042360048003e3a007f003800757b, 0x32000000454300442600760040007e7a00353b00380000004300000000000000, 0x32003473007206000000003200227339003800251700000000000033720062, 0x4300420032443300340047003f003639007573007200000000634200430062, 0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_228_16 : (checkPacked V1_228 VJ_228 8 128 255 255 254 0x100000000020100010003 0x1000100000001000100000a020000 (.mk 0 0 [0x3200000000004342004472002234003300380500507b00751473085307, 0x32003700060e7c7a1e0000000000000072006243320600050044330015340000, 0x7300720022636d006900470f0000000000000043006200427227002634003335, 0x620022554300420036350045320033004703000042380800000000, 0x1413002d006c6a000032680000000000004332003373620042002200637200, 0x80000130f0017807b0000000000000000000000643473003303620063007232, 0x220032000000000000720022000362324300420036061f00706f000e0038, 0x4300726200420022330563323c0018080314000f750000, 0x42060000000362004200227d0079692000000000323500050047003700550300, 0x370064142d000e05060000000000000000000043133200337200224403056200, 0x1432350000006232002247000000004313720042370000000003220042004400, 0x6232002200156344001442000000000000004443220042003865000800453400, 0x332720d0000000042033300322d00000000000000000074330064347200, 0x726b05002703250000000000003222001362007363007270001700160000, 0x433200331372002200420000000022430044003708002f006d66, 0x4a081d76000032666d006b0000000000340022003335327200000072006232, 0x500226200441443003233003400730374630064007242, 0x6700656e002600000000000000320022724366640044140000320022000000, 0x7a00772505160000000000000000004200443400333214731300220008160015, 0x433200350322001362006574005500720d7c00003266007e007d, 0x357a004700000000000000000033003200443400142264001373620063007200, 0x3200000000000000720042002200086275006f0065006a00536d006600647c, 0x500153442730072004303620032002200136300536d006a7900647c7a0000, 0x32001300000000000000000000])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_228_17 : (checkPacked V1_228 VJ_228 8 128 255 255 254 0xc0100000000000100010003 0x10001000000010001020002000000 (.mk 0 0 [0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_228_18 : (checkPacked V1_228 VJ_228 8 128 255 255 254 0x40100000000000100030003 0x10001080000010001020002000000 (.mk 0 0 [0x7472007363006264002442004345000500000000621342400058004600263606, 0x6800660075650047002646000000000000000000000066560016001303750034, 0x42440024000333320034006362137f7c28000000000000001373320033354800, 0x29050000000000130362420032650070690000326c0000000000000000006443, 0x7332334203450025001500136300627400246800767500003267, 0x47132979000000000000634300033300620042003216290000000000000000, 0x7f007e7300000000000000433300030072004225001563006269000032670e, 0x72004200000000000000442400346300724200320043330062000033004227, 0x34430042007363720032330062000000000000640044736200634333, 0x240055747e000000000000340300244342004a0048003c1300687f7c180000, 0x3233003400747303006343646e007d6b004262000000000000004264631334, 0x347006800286e0766006c006700656300000000000000000000003525150005, 0x7675000000000000331300034272003200007200420032000000000042134300, 0x340300244300425533720032007363006200650000000072003242004400, 0x757325003533720032550065637a6600620076797c0010000000000000, 0x320000000000000000])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_228_19 : (checkPacked V1_228 VJ_228 8 128 255 255 254 0x40100000000000100010003 0x10001080000010001020002020000 (.mk 0 0 [0x6443353b19231800000000000000646242007500652500740014030023733606, 0x43007200625d1f000000007300030072634300623f0000000000007444736200, 0x340014433200330003736200630075790000003303770000006300330003, 0x54300261600153463337200807900741f03190000000000000000, 0x34634372006232004200003274008079007f7300000043330000000033620000, 0x376790000000000000005444300330334637723190000000000000000000044, 0x6400770500000043004233170000000000250015630062690067000032003300, 0x5646004243004a007800680000000000624200320072004500356300751400, 0x1500141007180000000000430062004264007473330072000000000000623233, 0x4300337200623d3a08003700752500000000003335740023730072006800, 0x55444500350034647363006572006200140003433200, 0x72006200730003433300000063000343007200624032003d3b006f1f0000, 0x76001543000000000000000072007300032335001563344300620046004800, 0x3200727300000000000000000055006400357300033300344400476372006274, 0x74320033730072780000003200337367000033773b23000000000033624200, 0x740064447300036372006200750065350015433d3a0000000000000000341443, 0x6655000062450047004c00000000637200620073333e43320000000000000000, 0x6200734332000073000062000000000000000034643362030075730072006800, 0x165500656334004e430067667c72000000000000000015000574006463037200, 0x44330023003403660015634300000000000000000000007433002303440014, 0x750015050065556668000000003200160075330034237f73000000000000, 0x32163a0000000000001403620063002300076400746e0000627e007d7a000000, 0x15330034000062000000004200320300236300003205003e0058000000006203, 0x623500])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_228_20 : (checkPacked V1_228 VJ_228 8 128 255 255 254 0x500000000000100010003 0x10001040000010001020002000000 (.mk 0 0 [0x4200240032004800364500353b3a150037732600252012002b001b00590054, 0x2442640062004808160035150005006873006300433318000000000000000033, 0x74643400720032423300620d0080007d7c7300000000000000000000743200, 0x371600153000000000000000003372006200320500257500656e0000000000, 0x34736200630014333200440043004247003d00353b3a25, 0x34007264730063006700460043006200762700170000423f261c3a1633280000, 0x730063004300720062003532000000140073750072004b001700000000007400, 0x35004400430072000000000014720062630043006900780068270046000000, 0x751f0080790000347700367306000000000000620063320045157400340075, 0x4300760000000033747305001d3a000000000072006232000000720062320064, 0x5545003572740034730062006364004432470037270046004200, 0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_228_21 : (checkPacked V1_228 VJ_228 8 128 255 255 254 0x900000000000100010003 0x10001040400010001020002000000 (.mk 0 0 [0x43420065350033723200757400640044340f002d13005c005900220012, 0x15320000000000000000657262004235003343340063321774007f0000000000, 0x7343620042006300337d00000000000000650500254235006300334334, 0x3473003300630000000042390055003826003600337c00003300428000, 0x16003700753425000000420044006334270000004200440043340f001d0000, 0x6300640044340033424f320000000000000000423200440063720015453b17, 0x72006234006300436500553500644442004500381600360033000000, 0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_228_22 : (checkPacked V1_228 VJ_228 8 128 255 255 254 0x100000000010101010003 0x10001040c00010001020002000000 (.mk 0 0 [0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_228_23 : (checkPacked V1_228 VJ_228 8 128 255 255 254 0x10000000000030101000b 0x10001040c00010001030002000000 (.mk 0 0 [0x32620072030077007668006b7a004716007525001505130030001e10, 0x45003500057434723263330062501f007000400000000000, 0x357400440062643234730063007200421500750066466725000543002d006c33, 0x3233801c0830000000006243004233007200000000000000000000000000, 0x7400737200627500362500050044433200373300501f00172000, 0x6232430042003600652500350600747303800000000000634372006232000000, 0x3200330045003803050050000f7b000e00170720000000000000000000330013, 0x3216000e00000000000032003313007265006200000033420032006200630000, 0x42000333003200000000006300624300133332003518056d0072000033004200, 0x5330047002544320040003d34003f1c007000800000320000000000004362, 0x7200623265001376050000620000420000000000350064730072006200140043, 0x5543007200145800686400636e7c7b000033003276007e7a0e000000000000, 0x14004306343379640069003856001700360013000000000000000000336242, 0x1d6d751f067b0000003200330062140000000000000000007500650073450055, 0x3343747f1c000000000000004362130014320033004707003600000033320034, 0x153433720014440062320042007473436b6500000000004400146300, 0x6232004280000000000000740044006343720062320015330d0000000000, 0x64001462327300720043003f330035000000000033430073720062322d0500, 0x32353b0000004313370000330062470000330042003200000000000000007463, 0x45341300333543000000623200420034004e0056004b00490000000013720062, 0x6232350569000d004700370000000000000000740063720062007300446500, 0x328000000000000064004363723200733300135000000072326f1f0000000000, 0x320073000000001400330013430073637200004300626905000000720062, 0x624332001500143300000000000000337300137200623200747a006500763a00, 0x44630055000500737200])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_228_24 : (checkPacked V1_228 VJ_228 8 128 255 255 254 0x100000000800301010403 0x10001040c00010001030002000008 (.mk 0 0 [0x4200360600800050201c000000000000006343006223320033747300721e0010, 0x4270000000000000000034736300334323720062326800000000333200343b00, 0x736300436d660000000000000000005500450005353443320033002523747300, 0x7300724400420000000000007462007200454300447363000000000034003323, 0x23003444006555437463757300000000000000000035000543333200232574, 0x4300721400450023083b3a160035250500150006000000000000000000006433, 0x42003200])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_228_25 : (checkPacked V1_228 VJ_228 8 128 255 255 254 0x100000000000301014403 0x10001040c00010001830002000008 (.mk 0 0 [0x330013003238004600363a076300697300761600152d23000000007343233f20, 0x250013051664630069070065006766737c007f00787200000000000000000034, 0x5818160015001400000000340044630033001343000000000000000043003300, 0x3200330042150563001300626480737b00000000000000000025050013736368, 0x6232004200000000000033623200421514001363006b650069000000000000, 0x74004443347363330032004600420000000000334200320000, 0x3263007200660036006500777a3a0075])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_228_26 : (checkPacked V1_228 VJ_228 8 128 255 255 254 0x100000000000301010403 0x10001040c00010001830002004008 (.mk 0 0 [0x43232d2000333f000000430013000000001300640034440055006d6358688072, 0x17664328500000000000550045440014006343733d23000000000000347363, 0x7600000000140034006343730000000063430000000000007300630013640067, 0x730013630033690035000000004500153300340044001443001310073c3b0038, 0x3443003314007300150500656323001367006d646628000000130000000000, 0x65550000006300332300000000001400353400334300736347000000000000, 0x25057423730058007500000000000000140033130073004345006700160523, 0x154500353b3c00004340232f00000000000000450043003500140033001315, 0x7400140000006343000000000044736300334300130000000000430013470049, 0x7e10283a7a002e1e000000000000000000350013230573162500150034004746, 0x3d006800771773000000000000326200637333740013000032770000330062, 0x327300350574330034000000000000000000640044433332001462006367007d, 0x32001373347400807b00003200004300620000000000000063004300624200, 0x64146315002523001300681700660077653273003f330000000000622342, 0x350005623200550068005c006a006b6d7a000032770000625600000000000000, 0x7300270700065700474643005a003800790000320000000000000043230013, 0x5600185700671428007707266323001365004500251564000000000000006213, 0x130070006a006f67006000750000000000000000000000000033420032006200, 0x1564430044230000000000000000333200346244001400436373007800562300, 0x330032730063001300])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_228_27 : (checkPacked V1_228 VJ_228 8 128 255 255 254 0x100000000000301010003 0x10001040c00010001030002000408 (.mk 0 0 [0x62007332504600000000007362006379000000330377006e3a1e0000733606, 0x1400050038003700666534320033350015000000000000633300230372, 0x3630033720062007332430067282500354c00490000620032403b23000000, 0x3433723243004244006700376303006248180000000000000000000014, 0x740067050000331700000000000032340325003c0035430049000000000000, 0x7463006400254323353b0e180000330062003200000000430062004200751473, 0x6800674532167c0076201f000000007300030072634300623f00000000006200, 0x3720062333200347b007700000000000000730033630072006200, 0x4434733336000300461600255500450015430000000000720062730003433200, 0x14003363437200623d3a00003375001025000000000000000000000074720062, 0x3004472006200144800380036004c433200000000000000450005644400, 0x45054300737555006563720062327400762700233a0000004372006200000000, 0x73000363430072006200000000000000000000000066004600644400, 0x620000320023006278080e250000003200330023006200747300720068007515, 0x4532003534001473330003430023007200420064006563000032, 0x630033437200623200753d3a0000000072006232002373007400650000, 0x366700777a0000000000000000361605444200323300346300030062780000, 0x430003007200620000000000000000430003006232003533740034002707, 0x74330023006444430372320073630062006f00807b0078000e16, 0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_228_28 : (checkPacked V1_228 VJ_228 8 128 255 255 254 0x100000000000101010003 0x10001040c00010001030202000000 (.mk 0 0 [0x4233003432370046003f00353b00000074720014360300003245007f2f15000b, 0x42333600000000340014620043327503000d7b00003200004200000000004300, 0x43006300423200336420000042690000428000403b0000330032006347000000, 0x3414320033354400456400630000620014006300004300330042000000000073, 0x32480000634700380872201f7b04070300000000000000000000004372006242, 0x33001600550605746532000000730063006243004200000000341400330045, 0x654434434200620072007600682800363200330000320000000000000034, 0x3200330000000000000000734243720033006300460055066532000000000000, 0x6500550500737d74007f00000000000000436200420072353900470036640063, 0x62726b000000423200338000177c0000000000003400140033324200436400, 0x5500695800686400636e0000000032007514727e000000000000643432003363, 0x60017657200003200000000000033004232003462000000724200626f000032, 0x320400636f003c1675272e000032003300000000000000620042333200340016, 0x42320000007200650073006f00686d0000328000107b007d007e7a0000000000, 0x6500660006050075007e007d7c00000000000000046342004333320000004300, 0x7800657c7a0017050700060000000000000063720062420043320033007400, 0x43620042006300143274007b73])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_228_29 : (checkPacked V1_228 VJ_228 8 128 255 255 254 0x8010000000000010001000b 0x10001040c00010001020003000000 (.mk 0 0 [0x333400240064006263120067005600770072006673007d7c2615050025001610, 0x3600263300341e000e087a2300767906200000000000000000000000420043, 0x2600250000000072006212003242004300377400800500000000004203003524, 0x3200480026660080002d00460500300036000000000033000312430042003600, 0x8000000032330e00000012003278004700370000000000003300420372006200, 0x25156234002464443243004200261600450500747333, 0x340024434200640045002633003200356300003248005005007570000000, 0x4200437200326300620074150025337a00004269007b0000000000, 0x6979150000327d0000327e7c00000000332332003400000000430042633300, 0x3200126e003d05001e000000000000720012000800270500752307006700656e, 0x32730003007263006423000000000000000024433362004200630003, 0x42120044730074333a0037340f00000000003463331200327e7c0000, 0x330032420044730075006b7d000000000042622400127300723707000e000000, 0x33320034781700270015057f0000000000000043002372120062, 0x7242004333340000000000000063231242004300723200333b00691d00807a, 0x6212420032004634003508007800660077000000000000000025622300050044, 0x430023007200])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_228_30 : (checkPacked V1_228 VJ_228 8 128 255 255 254 0x80100000000000100010003 0x10001040c00010001020003000008 (.mk 0 0 [0x6700656300683b780058003500367300727c0010003e3a2615050025000620, 0x3433134018100000000000000000000000000000340024423200431300230033, 0x6232004243004435000032670080133b005017300000000042004500, 0x6300432300624200000000000000000033321556550046360065630062420043, 0x4500152473133200424325000062444d00000042000000000000002473720032, 0x630023320043330062421326004b360046000000000000002300, 0x420036450544004300353b3a15000000000043330023130062320000, 0x6333137e0000000000000043620072422473007413353b7c00000000, 0x7332007242002444004345170000421d0f16000000000063620064170005137f, 0x6300686400003269006717007600000000000000000000006463620074340033, 0x717003f000042360000430033460500000000000000347332003300720062, 0x74636444420043623400240013000032000000000000004213327300800a0027, 0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_228_31 : (checkPacked V1_228 VJ_228 8 128 255 255 254 0x100000000040300010003 0x100010c0c00010001020003000000 (.mk 0 0 [0x4d7a0076790035330072061d000000000043330006730007008000767a180010, 0x32003777007600753a0036733900720000000000000000003432627300754300, 0x4300720062320033004800380000000000000033])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_228_32 : (checkPacked V1_228 VJ_228 8 128 255 255 254 0x10000000000030001000b 0x100010c0c00010001060003000000 (.mk 0 0 [0x62000333320034440036004500427a3a00380072060030201d08, 0x72280000000000000000730003330062420032550065630077740064007200, 0x3270007f73006323800000004233006200320f00761f26000000320033730063, 0x334200320062000664650045551500747d000000624200327700004200, 0x470037071f000000623200330042003800000000437232006200000000000000, 0x34006300624233003200000000340024322300002338000062420000330062, 0x6200767923060010001e20000000007200623200420023001e007d79000000, 0x426f000062000000000000620003427434733f0072000000000000003372327a, 0x7273500d330000000043007200030062320042004c3c004b34000000623200, 0x6300430062420032003500003200000000002403427300430062402500000024, 0x6343007200620000000000730003])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_228_33 : (checkPacked V1_228 VJ_228 8 128 255 255 254 0x100000000000300010003 0x100010c0c00010001060003000008 (.mk 0 0 [0x3200620075236d007d0d006b150005740000327e7300801b3003, 0x6242236400440063733f0f000000000000006343230033723274006200760000, 0x6f0067007f7c00000014006343003377231f0a000000000000000015050014, 0x1443003332646200000000000000000005006444746343003372320073006268, 0x4e00681e73007200004300721800000032330043000000000000001600743400, 0x3300620043007218007a0000000000000000433300320023006255007525, 0x25150500720074001406002f0a1f0000000000004300336232004264230072, 0x1600455515640014622300727400760075792d0000000000420032550035, 0x3200186c00363900286465080000736700000063430033772700000000000000, 0x3268000000000000000045746463430033720062320000000000003300624200, 0x634233400000006232003a001800370000000032646200000000007443003372, 0x620500740034642600385700371579006800777300, 0x3300720000000000000000000006640065157300636233740075443200420005, 0x32680a1800000000000000450035001500050044320034430062004264007473, 0x43006232100035002833000073007200653d000000000000250015747372, 0x3000363a000000000000000000157400440034006266007500056443327300, 0x75730072000000327300720605000000000000007362430026163300270040, 0x426800000000320000000000003342003215640074007f070068006b63006d3a, 0x35157400340072000600620d00637c002f730000630062780000003300723200, 0x4372006232000032000000000000333200])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_228_34 : (checkPacked V1_228 VJ_228 8 128 255 255 254 0x100000000000108010403 0x100010c0c00010001020203000000 (.mk 0 0 [0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_228_35 : (checkPacked V1_228 VJ_228 8 128 255 255 254 0x100000000000118010003 0x100010c0c00010001020203000400 (.mk 0 0 [0x720042320034747300000000000072004232003473627400630075033a0f0010, 0x723200330048460036740300733900380000000000000000003362004443, 0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_228_36 : (checkPacked V1_228 VJ_228 8 128 255 255 254 0x100000000000108010047 0x100010c0c00010001020213000400 (.mk 0 0 [0x6200630067460036450035000547002717007542740016330038322500370a1f, 0x550063323500050045247233003674426f0000000000000000000000004473, 0x4500354233003874322f6400000000000000000000004665440034, 0x500447455320035330034247300636d42000000000016550044240063624b00, 0x4332000000000045330044480008470043004c24000000000000000075006500, 0x7200247435371000006200003200000000000000347200626300334700757400, 0x63720074003224333d7900360075253a00000000000045730063004300426200, 0x3200000500322400000000000074647300636200420000000000000005447300, 0x1526403228000000000545003515000000000000004400630072006234424533, 0x1500340072004704264500350008006f767a003f330000000042004700270025, 0x1500000000000000347300636425040062424c00000000000000250005007444, 0x441604000642000000000000004434734204624b00000000440400634200626f, 0x3472006242000600750445000000000000002573006300743400, 0x647300636200654200451544040000000005647200040042, 0x4362004200720033004700174600363227000000000000550573006300744204, 0x43620072004274150544370000323e3a00000042324f0000000000, 0x33004200000000000000342400040033320042003600264525004300353b0000, 0x56400747200000000330032420600440800000073620063377a0076790000, 0x324200430039770067003600571700370000000000000024423332, 0x32])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_228_37 : (checkPacked V1_228 VJ_228 8 128 255 255 254 0x100000000000108010007 0x100010c0c00010001020213000440 (.mk 0 0 [0x437400627200730076756e170000000000730063620043007200423224201e, 0x6d574e006f004c00471000000000000000000000065545003500156304320024, 0x63334200623245005000000000000032004200150044626500630045354d00, 0x240046330036060a000000000000000033420032067235001525006300000000, 0x43003372004232670077240000000000000000624264057300630074, 0x63320033006245444200430037743400003200000000320063720062687c, 0x333245444200650055002515000672006273006300787c0077000000000000, 0x624200730065007633320a007e79003825000032000000000000000000340043, 0x74050046263200251534330036060a0000000000423200000000007200, 0x7463720062007342640034006500660076443332100000000000, 0x4200380500000000000000433200337200427444006362006500640077000000, 0x32004500])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_228_38 : (checkPacked V1_228 VJ_228 8 128 255 255 254 0x100000000000108010003 0x100010c0c00010001020213000404 (.mk 0 0 [0x324200360063760044007b004b006574722e004800270573070006002515, 0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_228_39 : (checkPacked V1_228 VJ_228 8 128 255 255 254 0x10000000004010001000b 0x100010c0c0001000102020b000000 (.mk 0 0 [0x43004200726300621205006a1600656e0e007d0d7a0076791310001b, 0x62320033437200420036070012200513037d7c0000000000000000, 0x7200343200330047003800180800170700122013037e0000000000, 0x63320000000000000034157400730006006532056e003c72006c182f000000, 0x13003212330034007200003200420044003700361f001706076e00000065, 0x813060000000000000005343200720042006643006200061200150063000000, 0x720042370000000000620032003373006312000343004200362d6e1d000e0016, 0x15740012000564001400633200334300423c49004f00003300324700004300, 0x33001242003200430048030000001200000000000000006573004535, 0x47340033007232003a006800370500207a001600000000004473620003430042, 0x73000032187a0833000000000032734300560063007500620000000012007300, 0x320000030d6e007f1f0000000000000000000034634200430062173600350032, 0x624212004317006515133f002e003d0d18003c7a0020000000004333004200, 0xe000000003312003200000003006233004200320000120000000000000003, 0x430072320003330048003800122d080000000032000665002500631500721713, 0x4200157400636532000000006200320012420043003700160600000000, 0x42004300323300620000])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_228_40 : (checkPacked V1_228 VJ_228 8 128 255 255 254 0x10000000001010001800b 0x100010c0c0001000106020b000000 (.mk 0 0 [0x32330334002400636400567c73007278006600772615002505230020002e, 0x54463420043003533006216792f008000700050004000000000000000000000, 0x6200640006005515443473423233000000000000000000000015347300720032, 0x657463])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_228_41 : (checkPacked V1_228 VJ_228 8 128 255 255 254 0x10000000001018001000b 0x100010c0c0001000106020b008000 (.mk 0 0 [0x363900380000003300423200371500000033620032760050000e0812262f23, 0x353433003900787472007e3200000000000000003362320044730003430042, 0x3200124200433b00470037747e00004200430035006276790000000000000042, 0x42123803000000000043000333004232001262807f000e080000000000, 0x4203642400630036330034000000007232001200000033006212420044, 0x1242004700640046003700000000000300720062323c00460500300036000000, 0x320012030030003d003705001e7c3a0000000000000000342433620043633200, 0x75380050004f007e792c0000423f0f00000000000000000024337273320000, 0x4200000000000000000015000500644342004400246300627433323400760008, 0x420500323433004800382d79000000000000440024334200430534000000, 0x627e0000000000000000443400623200734333004200360600350576000000, 0x32003b00380037330e0000000000004300427234003200460037337400240073, 0x4200430032770070006000370035337a80000000000000620042002574340024, 0x4332004233006500257800680662660000000000000062326343004200560000, 0x3264435000000000000000247300630032053325060026004548000000000000, 0x6500753400153300247400350500731700000000000005007400340044006333, 0x43244200340026007515003533003200370000000000000000430042720032, 0x65003244344300623300420000000000730063433372004200320000000000, 0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_228_42 : (checkPacked V1_228 VJ_228 8 128 255 255 254 0x10000000001010001000b 0x100010c0c0001000106028b008000 (.mk 0 0 [0x23720032156463006242120044330040003d7d0048003800557e7c, 0xe000000000000634300423300237200620032120f6f001d087d0000000000, 0x43004234723300230024120032003c39003700170700001274, 0x653473270f0000000000000000670065640063126e0d7a00080024730e000000, 0x767a007f004f003f002d00460000000000000042004423003312003274007200, 0x12003323003a00377f006b00807a1d0000000033720062003200740067007500, 0x67006864006c6e0d7a000800247300000000003212003323003a0000000032, 0x42720062003212007500651500760074])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_228_43 : (checkPacked V1_228 VJ_228 8 128 255 255 254 0x10000000000010001000b 0x100010c0c0001000107020b000000 (.mk 0 0 [0x34326443004200070600453305007f005879007280180010, 0x57443620064730072007525343300780f790000003337006400450038007600, 0x7362006343004206007a3a0038000000000000000000])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_228_44 : (checkPacked V1_228 VJ_228 8 128 255 255 254 0x100000000040100010003 0x100010c0c0001000102020b000008 (.mk 0 0 [0x4234337e006f00472f000000001300720062421200443f0000324f7c0f, 0x65000564341273320033444200434500670066620063007200, 0x636e00000000127200066500637e004717007f000000003200443400000000, 0x644443004200743473320033120076150072006662006a780068, 0x7433120032000000000042001200057433380800470037062713000000000000, 0x430076640012750062006566007d006c740000126700000000004300420035, 0x3600407b390800001200000000000000000000450025000572321544007342, 0x43420044340032330000000000000042001233004420])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_228_45 : (checkPacked V1_228 VJ_228 8 128 255 255 254 0x100000000010180010403 0x100010c0c0001000106020b000008 (.mk 0 0 [0x3a00370006340035152d000000000032001300490036394500373400352e0010, 0x646372006200323323004313424400560046470016, 0x7c0000000000000000003424004333420032450035057300131523003f0f0000, 0x16343215627544004342450065051300726463006973007d, 0x3606000a13002766007630008000000033006232007223790000000000000000, 0x6200000000000000000000000035001573050064443463006225004543004200, 0x3200003300])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_228_46 : (checkPacked V1_228 VJ_228 8 128 255 255 254 0x100000000010100014403 0x100010c0c0001000106028b000008 (.mk 0 0 [0x343300323800462600251d0000234f1300000000004300724233133f007f307c, 0x3e003d004000000000003372003263002324487d007a00621800780000000000, 0x337242003200644400656300430000000000644400243463, 0x3200000000420032440043006573000000004473430042])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_228_47 : (checkPacked V1_228 VJ_228 8 128 255 255 254 0x100000000210100010403 0x100010c0c0001000106028b004008 (.mk 0 0 [0x46003600234800000000334300230032001662007200426513103a18007e001e, 0x7200620044420043360000000000637233003242004300233e000033003200, 0x4363330062003200000000634362461600000000000000640024730023346333, 0x4800440028333c00680000006200332400420032000000000042002344003400, 0x16007679001f0000000000000000003574640034630072006200434200324700, 0x55320035330034730072646300003248003d006200460065, 0x4400243300434200320046003506006705000043006200420000420032, 0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_228_48 : (checkPacked V1_228 VJ_228 8 128 255 255 254 0x100000000010100010403 0x100010c0c0001000126028b004008 (.mk 0 0 [0x6524730023636200053413320033350015644e4b006800454818, 0x6e696800000000000000000062323500471300337334003d003c3f0000000000, 0x4e006d0066006b00000000000000423400240073003332160025750035001574, 0x2413002572420015740000000000000044002434004333002313724200326f, 0x63240043130073403b15003d0d00000000000000000000003544004300330534, 0x555600003250006d0000324642000000006300331300724200624b00000000, 0x4313002300240000000000000000441300230024004372003233630062340039, 0x62420024733200134300563600350044000000000000003473620063320033, 0x343332002443002300000013006242403a0050630a00000000000000006463, 0x64230043337200420032006500626916107e7900000042320000000000000035, 0x500450062000000004300230025441500056700070e170000000000000000, 0x66000000007473438000761e000033007200620032001523000e000000006315, 0x320000240000000000000000004342003433720032740065002563006d640062, 0x13006370000000004300233300426200327f007e00802f0000427d7c30080000, 0x320035434200450023006255002500154405006c747300000032003362004200, 0x4300724200450035746300643400327333001300230000000000000000000033, 0x3574443300323600387364006500760046000000000000000000, 0x73437233003200630062002400780600003276004010004f0075792c0000, 0x3a00353b00000000000000000074443400433200334200627300636500000000, 0x62004224551564007473007278])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_228_49 : (checkPacked V1_228 VJ_228 8 128 255 255 254 0x100000000000100010403 0x100010c0c0001000107020b000008 (.mk 0 0 [0x2600350a003f0018330000323d00003268000000004372006233004200327828, 0x7664630062665644004600250036001655454200431574003400757332001707, 0x75550072797300740500000032000000000000000000000000000000000027, 0x420032680000000000000000066215006500450035630056007a00590068, 0x25347363330072003200434200440027170d000000006333006200324300421f, 0x3300620032004400254300426364007279730074000000000000000035006200, 0x7500])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_228_50 : (checkPacked V1_228 VJ_228 8 128 255 255 254 0x100000000000100010003 0x100010c0c0001000106020b000408 (.mk 0 0 [0x6200630013034316000000006372006200734300422e00004258004600263606, 0x59006b00660075650047002646000000000000734215440024007d7c00000000, 0x3330034006362137f7c28000000000000007200620032036300640015187c00, 0x33720032740013660070690000326c0000000000000000006443424432002400, 0x62004200321629000000000000000013034200343300325600473800000000, 0x4713100000000043004232003300036300628079290000000000006343000333, 0x64633372006200320000330042003200000000422500320015006263006400, 0x7400444333004200000000003443004200736333000000000000430003004273, 0x300150064633a7e7c180000000000000035002500056372003200626400, 0x63003343036232004200663500470064173a0034137f0000, 0x44320034740055560036260300636e004c6b780028437a0042620000, 0x63433313724200324766006500036e007a006d00676a0000000000000000, 0x35006400000000000000001303420034337200320063156400000000000000, 0x325542740064006270000000000000007300434232003313000368004845, 0x3424420043331300037200320074000766550065630062797a7c001000000000, 0x320000000000330362004200320000000000000000000005006400])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_228_51 : (checkPacked V1_228 VJ_228 8 128 255 255 254 0x20500000000000100010001 0x10001000000010001000000000002 (.mk 0 0 [0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_228_52 : (checkPacked V1_228 VJ_228 8 128 255 255 254 0x60100000000000100010001 0x10001000400010001000000000002 (.mk 0 0 [0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_228_53 : (checkPacked V1_228 VJ_228 8 128 255 255 254 0x20100000000000100010005 0x10001040400010001000000000002 (.mk 0 0 [0x724264003314006362006b0000004262006b1000006280327b130e001b, 0x75343233000000000000004300426214160057006800636e007f3200000000, 0x4640046150000000042723206757b00000000000000420074000477006872, 0x6200071432138000000043130042000000000000006333720062423200430007, 0x46140f0000003200060046005562006b00661600202d000000000000420072, 0x1300000034001400630033130062000000000000004300330042326200721518, 0x652f00000072006200734300423f00003300624f000032003400631d180d0f17, 0x65640063157472320000000000620063430042323500000000006225640063, 0x4215003305430062746400047234320077004700636520000000000000, 0x862006776000400660564006f150063652f004f0000423f0000000000000000, 0x627233320034440000000000000000000000007434730072320033, 0x2800372710004f1f000000000000000000053342340062320073430464006300, 0x400000000000000003400433300320073000574640063650077004700723c00, 0x3372320074140018080068640069650015050000000000430033620072003718, 0x33001334141600400020006a6e0000040000000000000000006300, 0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_228_54 : (checkPacked V1_228 VJ_228 8 128 255 255 254 0x20100000000000100010001 0x10001040400010001000000000006 (.mk 0 0 [0x44240014347233362600464745004342004b00004240323b132e001b, 0x7300330072002400620014004200364400434e320000000000000000, 0x44006615000000423226353b0000000000000036004833003800357472327300, 0x42171432134000000000430042740014130000000000620042320063170024, 0x780068180066142f0000003200260066005542004b00461600200d0000000000, 0x72006200730015450014004313004200000000000000130062004232740072, 0x450f00003300427f0000000072006200423200744400431d182d2f1713000000, 0x453432000000004300330042326200630057004700000000004205440043, 0x7363003300426200650005254434320037004345200000, 0x330072001800084200473600240046000544004f150043450f006f0000427f, 0x7362150500423200336300144400430000000005320074640000000000000032, 0x74643462006373003300727c000800770730006f1f00000000000000000074, 0x15000000000000004362004232007434730033007200772400000000000000, 0x240000000000000000003400241474723200730065000828004844004945, 0x4200000000003313007200421800160015261000500020004a4e])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_228_55 : (checkPacked V1_228 VJ_228 8 128 255 255 254 0x40100000000000100010001 0x10001020000010001000000000002 (.mk 0 0 [0x346443004400620000326c0d747c006800000043330042807b130700200a005c, 0x7232007363006270004500004300420000000000000073000300423263007200, 0x4a003d3400004300423e30000000006343004200000000000000000043330342, 0x430072004200000000000000006200430600484d3a00680037001328324200, 0x3300720062470000000000000042036200633300360026001516003532283a00, 0x500753500457362324800000000000044004333420034723268000000630003, 0x3200000000330300423200000000000000000000150074330003003464240063, 0x7200623400473700070023440042323c13270020000000430062000300720042, 0x4250006500480000000000000064440004736342003323006200000000000043, 0x72423262006a007d7400006300627e1000000000000000447300723200334300, 0x600757232087a000042000000000000000064730063007600380077001308, 0x7300743248000000430042326700000000000000620063234200430033730074, 0x6573723255007d694268000000000000000063000634003335002362007205, 0x6200000000000000000000000000750074330034002325003544450015050043, 0x620042007232000000000000000035001555450025050072320074632300, 0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_228_56 : (checkPacked V1_228 VJ_228 8 128 255 255 254 0x500000000000100010001 0x10001060000010001000000000002 (.mk 0 0 [0x6300433300000000006200630042320035390075730800252d00260400590054, 0x6000000000000000000000000005515007472624232060075006828447300, 0x45150034624232260035004808647300630043331800050d, 0x4200430072320034007579003533000000])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_228_57 : (checkPacked V1_228 VJ_228 8 128 255 255 254 0x900000000000100010001 0x10001060400010001000000000002 (.mk 0 0 [0x62340774007f00000062006400440063341f002d03005c002a000a0059, 0x624234730033326f0000000073003362427d0063000000320034420043003505, 0x35734332003300726242340e00287c008000000000000000003543, 0x652500004200442734003f0000004200440043341f000d0000003300000000, 0x3574634262006400444f00430000000000004472423200736200630075, 0x62000000330032420044000e00083c003d0040000000])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_228_58 : (checkPacked V1_228 VJ_228 8 128 255 255 254 0x100000000000101010001 0x10001060c00010001000000000002 (.mk 0 0 [0x360026050075006534003335003772320700202503005c002900090024140004, 0x74003334007556163500150036006600636f007e7c007f7200000000000000, 0x344200436232000042000000000000000000004473004362420052, 0x33720062520042001536004600434f003e007c3c003f321700200500, 0x440043006500457400732500350077006772320000420000720000, 0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_228_59 : (checkPacked V1_228 VJ_228 8 128 255 255 254 0x100000000000108010001 0x10001060c00010001000001000002 (.mk 0 0 [0x63006272456400524200440035331f0d007e39320415072303, 0x7432000000000000067245004433000000000000003534624200477300637200, 0x170016007734723204150000000000000000004200453c483300381700160037, 0x631f33797232000000000000000000006242006500457c003c687300630078, 0x66500647300630000000000440042007573])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_228_60 : (checkPacked V1_228 VJ_228 8 128 255 255 254 0x100000000020100010201 0x10001060c00010001000009000002 (.mk 0 0 [0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_228_61 : (checkPacked V1_228 VJ_228 8 128 255 255 254 0x100000000040100010201 0x10001060c00010001020009000002 (.mk 0 0 [0xd7c0e130000000000000000621274001505006300526500757b004700371307, 0x1267007f00006300627e0000003312003247000000000043005200423372321d, 0x4200433200331200720052006562080064007e007d0000006500526200000032, 0x4300350072650064006b00630000000000003362427232000000000000730063, 0x250527002615006f00472f0000630062807b00000000000034524232001200, 0x6350043007400644273343200330045007200680077620075, 0x480500000000723200000000003400730033623200424300440d006800000000, 0x7274797700680075000000000000006400447363007200624200433332003500, 0x336200])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_228_62 : (checkPacked V1_228 VJ_228 8 128 255 255 254 0x100000000080100010201 0x10001060c00010001060009000002 (.mk 0 0 [0x103a007800680b28000000000000130072001666157400340075790078006820, 0x4f0035330000624a42004b000000000000644300447242007362006337000e, 0x3000000042000000000000000045001562006473634372000000000043453247, 0x330044630013420043007262006473000000626400630000327f7c0068, 0x72420043030062327c006f003e00340047002616003f00353b000000, 0x1300034472320073750035450015680700000000003300720062004200033200, 0x62007600427900807b0047130300000000000000000000000016424300332574, 0x6232004200000000000000000000152400053300346374004464723200734300, 0x1555350044740034003363723200734700170045436442161300000000000043, 0x64003463620044322f4a00000000000000000000000000367500652500, 0x34004443000000000000000000336200260565004535001564320044433a0000, 0x1500170036640044003d32000000000033003635001564322d080000000062, 0x400017740034000000003332003a0044627f7c000000000000006234003335, 0x640044003443623200420063000000000042004700273b0d0005007e0080, 0x64430044626300723955740034007e570077004d003d007b00357333000000, 0x66573006344426200644a004830030000000000000000000000250032, 0x326667000000000063720062323347000000000043724232680000000000, 0x6300330045623200000000000000005500153544004500247400057343004232, 0x3300050074004473430042326713001f00000000000000003405002474357300, 0x75736232006b0068006600454800000033007200620006360016470000000000, 0x6003555450572320000000000000000000026166400336300062500150500, 0x6500456432004443004200357333000000000000000000004200262500151666, 0x346263])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_228_63 : (checkPacked V1_228 VJ_228 8 128 255 255 254 0x100000000000100010201 0x10001060c000100010e0009000002 (.mk 0 0 [0x62006474003424330046167a000000000063331343004272007e3c3a2e17, 0x1f7c0027403b00000000000000000000423332240013760066657400000000, 0x42004473723263006200461524003c0080007f001e1618, 0x326200650055130000000032000000623200424300680028181324001f350000, 0x7343000000623200003200430067421300004244243000000000000043004264, 0x1544420065004a00660075250000003300720062324713000d00000000004515, 0x623200660064004826153442004b000000000000000000646200637232330043, 0x130033347300320025004842004b000000000000000000000045723300630043, 0x34634200430062733300723600062400052300000000000000006362230043, 0x3332003400361500775500757300723c3a10000f2400000000000000000044, 0x62004232330047000500440000000000000042])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_228_64 : (checkPacked V1_228 VJ_228 8 128 255 255 254 0x100000000010100010001 0x10001060c00010001000009000202 (.mk 0 0 [0x43003300426415130062727f001e18100000004232402f3b2514001b, 0x330072006200421d000032670000006200630000000000430033130042326200, 0x6400690005150000000000000074640024347300726200633200338000004300, 0x42750000000000000000000000007444340024736243003342006372320075, 0x444300330042340024630062723200730015132000003265000033, 0x72320074420043006700000000007362006342004332003300721e0037000000, 0x3800080077005500672645420043003707000600351320000042000000000033, 0x723400436300620046420044322413303b000000000000000032, 0x560016004400000000000032330043281544500000621e004e00482642004b34, 0x423216004b0000000000454244000000000000000033720064630043006232, 0x624c104e003f00000000000043130062420033730000623200490048500000, 0x12003f17000d0000620000420000000000006200151342001644004332005000, 0x320000000042623200052d00000072006232004227340040004f3b0075006525, 0x333d3400000000423200000000000000004424007300430033637242620005, 0x64440024620063723342324f00273c0000000000420035157374, 0x45420043320000007200620042320000004300423200330000333874000e0000, 0x45520043004200350037480038006774343200003300000000000000622426, 0x427724003f0000000000003342003900373a0077003574151f12000000000000, 0x15054400643462007273003332007d006c6d74007f007e7c071a000032670000, 0x35430074640072420044347332003362000000000000000000002500, 0x73006574000000000000001505636200720074323400000015620000000000, 0x67377900760039723200000000000000000006644400436242006300757232, 0x74007300753420003f0018])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_228_65 : (checkPacked V1_228 VJ_228 8 128 255 255 254 0x100000000000900010001 0x10001060c00010001010009000202 (.mk 0 0 [0x1200357439003707004f0000000043620033007200423227003f0067171a001b, 0x1200004277000042003200000000000000007200730065001500053442004332, 0x5500453205646200636500757300723c00000000001505006264007232007416, 0x4300423200330072000000004300336200423200000000000000000035150025, 0x70045003606001675006500732534003574723200000000620063, 0x630075180000000000003200720066001674736918007800680d2800000000, 0x72390f000000000032004500354600383c00363a2e0000000043003300423262, 0x4300333200740067003513270000000000000000145500350500747332003300, 0x1473630043420033006238003d3c0000324f003f0f1300000000007200624200, 0x6300624200000000000000443400147362006343320033000000000064004400, 0x6f00767900440067000000320042006669004400680d000000003200330072, 0x63327343004200666900680000000000007200624200353b0046003332007d, 0x4462])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_228_66 : (checkPacked V1_228 VJ_228 8 128 255 255 254 0x100000000000104010001 0x10001060c00010001010809000202 (.mk 0 0 [0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_228_67 : (checkPacked V1_228 VJ_228 8 128 255 255 254 0x100000000080100030001 0x10001060c0001000101080d000202 (.mk 0 0 [0x7200620042320000000000000044347232334200430038131f0020007d2d, 0x62060080757b2e071300000000000004620047006434130033004649004800, 0x14000400437234005542001d0046004532003509740000630033, 0x2f170000000000000000144300446400636562007200160004000574067f0000, 0x320062300000000000000034000473320033620063000000620072321a650080, 0x43421400043400720033625500250063327e2700000000724200630033, 0x340400430062427232057700466a00096400696e006700631f006c0000000000, 0x4300334272321404776e2f006700260063000000000000000000000000004433, 0x4256260036006300330000000000330032043900480500000000000000000000, 0x75157c00000032003400353900470037161a0000000000000014000462340046, 0x4300423332003400470075150000000000004342004400636200720037001700, 0x7434730033140004440043003572423200777a15626f007f2f0000000000, 0x650063157472323362000564000434471400000000000000000000, 0x640000003200000000003400334200453200356200630025057b080000000000, 0x320000000000000045001574000500043473003325004400634300426200, 0x630062420043343200350025150d7b0500006300627d00000063338074, 0x7c000000000000000042004300353409004700660006002516007c7232000000, 0x430033346242000000000000653473620063320033007200006300627e002e, 0x6247003639000000000000000006007200334262553404320000000000440004, 0x64000434730063003362320044430042004f0d2e16183a0000, 0x473430042620063007232000000620000000043003362004232, 0x5000000000000000000001574000500440004647362006300452534430042, 0x473007600353200747700680075153300070016])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_228_68 : (checkPacked V1_228 VJ_228 8 128 255 255 254 0x100000000080100010001 0x10001060c0001000101080d020202 (.mk 0 0 [0x34630073430033526200000033004200003400337c007f7772004739320725, 0x3376003674007e006e00473472320000000000336200425200720000000000, 0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_228_69 : (checkPacked V1_228 VJ_228 8 128 255 255 254 0x100000000000100010401 0x10001060c0001000109080d000202 (.mk 0 0 [0x623442323e00003247070006000000430033007200423217003f1327, 0x4200054432000000000000420026163532051e0040003d00434e004c00, 0x6300447300330032420043003e00083c000033003267004f003f0f1200000000, 0x42006700472d18250000000000003300324434164200000000000005620074, 0x62321d00670046167a0076791300000000324200680063004800000043003332, 0x4800350000004300330042000000000000724232006463006200080000007200, 0x2616004600434f003e007c3c32000000000000000073624342003234393700, 0x42000000430052004272000000000044520042])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_228_70 : (checkPacked V1_228 VJ_228 8 128 255 255 254 0x100000000000100010801 0x10001060c0001000109080d000602 (.mk 0 0 [0x44330072001343320042003655007515733400353900480038202a, 0x7333004200367232371700797a004800382b080000000000, 0x4362006300130032420044000000000033420043001300627232007e3c004810, 0x43450035323b004f0028005855007e006700740006007f00757b000000000073, 0x1372006200236564340033350015324827000000000000000000620063234200, 0x34634332003300420036390040003d3b00620067132300000000000000000063, 0x65734463621613000000000043420000000000000000001573007472006444, 0x770000000042004472320f6a0000000000000000003306001555004505430075, 0x4372420006452500350065550015054432006463000033, 0x454300333500150064443400420036723200000000720042003644320d280000, 0x3600060075006535440045050015435500646362423f3c000000000000000000, 0x321505007555003300720077006d2d003e004000173400000000000000000000, 0x42001516397b003b0075733300000063006242004300000000000000, 0x42004b0046006555454400000000230032007400050400757300726713000000, 0x5568000000000000000000000000332372053400433200250016003528000656, 0x330023723243004600060500157500356b007d006c744c0065, 0x32003500155505006545002563006200462342000000320000, 0x63003300063505007400237362004a4907007500452532, 0x747232733300436463624200446a0068000623000e00, 0x4200441534320035733300])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_228_71 : (checkPacked V1_228 VJ_228 8 128 255 255 254 0x100000000000100010001 0x10001060c0001000109080d000e02 (.mk 0 0 [0x7233320034130000000000000044003373000343320042340035392d04002620, 0x423e7c7a0e0000000042004333003600470037740075000000000000420043, 0x650055450035443442004313007232003325730074646200636e0000427f0300, 0x624300422700004300423639001f0d000032000000000000000000000000, 0x334200433400360706007262006b7300000000430032620064004700, 0x63000313723200627e001e18001f00003207003f3c17807b000000000000, 0x750000000000000000001362004400034300423216003e004b005d003b000000, 0x3463621532003513000000003200000000003533423200626300481700081304, 0x7200476213000042640410000000000000000000000000077644004500367264, 0x3243000355453400351563330000000072423200006300, 0x3500744473720043343200331342004500636564622d001e001d00671705, 0x420044006232000000004232004500360025153900000000000000000000, 0x260035330034003600166564006315720000321e006e0068740662006b130000, 0x35343200330063421543004464000000000000000046440055, 0x630032007362007206040036390000322d00050068180d006b0000000000, 0x42000000000000004333003200630072620000])).1 = true := by decide +kernel
private theorem cert_228 : NodeRefuted V1_228 VJ_228 IR_228 IB_228 :=
  (branchNode_ok (R := IR_228) (B := IB_228) (R1 := 0x100000000000100010003) (B1 := 0x10001000000010001000000000002) ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide +kernel) (by decide +kernel) (branchNode_ok (R := 0x100000000000100010003) (B := 0x10001000000010001000000000000) (R1 := 0x100000000000102010003) (B1 := 0x10001000000010001000002000000) ⟨1, by decide⟩ ⟨9, by decide⟩ (by decide +kernel) (by decide +kernel) (branchNode_ok (R := 0x100000000000102010003) (B := 0x10001000000010001000000000000) (R1 := 0x100000000000302010003) (B1 := 0x10001000000010001000200000000) ⟨2, by decide⟩ ⟨1, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_228_0) (branchNode_ok (R := 0x100000000000102010003) (B := 0x10001000000010001000200000000) (R1 := 0x100000000020102010003) (B1 := 0x10001000000010001020200000000) ⟨2, by decide⟩ ⟨9, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_228_1) (branchNode_ok (R := 0x100000000000102010003) (B := 0x10001000000010001020200000000) (R1 := 0x100000000080102010003) (B1 := 0x100010000000100010a0200000000) ⟨2, by decide⟩ ⟨11, by decide⟩ (by decide +kernel) (by decide +kernel) (branchNode_ok (R := 0x100000000080102010003) (B := 0x10001000000010001020200000000) (R1 := 0x100000000080102410003) (B1 := 0x10001000000010001020200400000) ⟨1, by decide⟩ ⟨6, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_228_2) (branchNode_ok (R := 0x100000000080102010003) (B := 0x10001000000010001020200400000) (R1 := 0x500000000080102010003) (B1 := 0x10001000400010001020200400000) ⟨5, by decide⟩ ⟨2, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_228_3) (branchNode_ok (R := 0x100000000080102010003) (B := 0x10001000400010001020200400000) (R1 := 0x1000000000c0102010003) (B1 := 0x10001000400010001060200400000) ⟨2, by decide⟩ ⟨10, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_228_4) (branchNode_ok (R := 0x100000000080102010003) (B := 0x10001000400010001060200400000) (R1 := 0x100000000088102010003) (B1 := 0x10001000400010001068200400000) ⟨2, by decide⟩ ⟨7, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_228_5) (leafNode_ok raw_228_6))))) (branchNode_ok (R := 0x100000000000102010003) (B := 0x100010000000100010a0200000000) (R1 := 0x100000000000102010043) (B1 := 0x100010000000100010a0200000040) ⟨0, by decide⟩ ⟨6, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_228_7) (leafNode_ok raw_228_8))))) (branchNode_ok (R := 0x100000000000100010003) (B := 0x10001000000010001000002000000) (R1 := 0x100000000020100010003) (B1 := 0x10001000000010001020002000000) ⟨2, by decide⟩ ⟨9, by decide⟩ (by decide +kernel) (by decide +kernel) (branchNode_ok (R := 0x100000000020100010003) (B := 0x10001000000010001000002000000) (R1 := 0x100000000020100030003) (B1 := 0x10001000000010001000002020000) ⟨1, by decide⟩ ⟨1, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_228_9) (branchNode_ok (R := 0x100000000020100010003) (B := 0x10001000000010001000002020000) (R1 := 0x100000000020108010003) (B1 := 0x1000100000001000100000a020000) ⟨1, by decide⟩ ⟨11, by decide⟩ (by decide +kernel) (by decide +kernel) (branchNode_ok (R := 0x100000000020108010003) (B := 0x10001000000010001000002020000) (R1 := 0x100000000024108010003) (B1 := 0x10001000000010001004002020000) ⟨2, by decide⟩ ⟨6, by decide⟩ (by decide +kernel) (by decide +kernel) (branchNode_ok (R := 0x100000000024108010003) (B := 0x10001000000010001000002020000) (R1 := 0x10000000002410c010003) (B1 := 0x10001000000010001000006020000) ⟨1, by decide⟩ ⟨10, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_228_10) (branchNode_ok (R := 0x100000000024108010003) (B := 0x10001000000010001000006020000) (R1 := 0x100000000024108010083) (B1 := 0x10001000000010001000006020080) ⟨0, by decide⟩ ⟨7, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_228_11) (leafNode_ok raw_228_12))) (branchNode_ok (R := 0x100000000020108010003) (B := 0x10001000000010001004002020000) (R1 := 0x500000000020108010003) (B1 := 0x10001000400010001004002020000) ⟨5, by decide⟩ ⟨2, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_228_13) (branchNode_ok (R := 0x100000000020108010003) (B := 0x10001000400010001004002020000) (R1 := 0x10000000002010c010003) (B1 := 0x10001000400010001004006020000) ⟨1, by decide⟩ ⟨10, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_228_14) (leafNode_ok raw_228_15)))) (leafNode_ok raw_228_16))) (branchNode_ok (R := 0x100000000000100010003) (B := 0x10001000000010001020002000000) (R1 := 0x40100000000000100010003) (B1 := 0x10001040000010001020002000000) ⟨5, by decide⟩ ⟨10, by decide⟩ (by decide +kernel) (by decide +kernel) (branchNode_ok (R := 0x40100000000000100010003) (B := 0x10001000000010001020002000000) (R1 := 0xc0100000000000100010003) (B1 := 0x10001080000010001020002000000) ⟨5, by decide⟩ ⟨11, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_228_17) (branchNode_ok (R := 0x40100000000000100010003) (B := 0x10001080000010001020002000000) (R1 := 0x40100000000000100030003) (B1 := 0x10001080000010001020002020000) ⟨1, by decide⟩ ⟨1, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_228_18) (leafNode_ok raw_228_19))) (branchNode_ok (R := 0x100000000000100010003) (B := 0x10001040000010001020002000000) (R1 := 0x500000000000100010003) (B1 := 0x10001040400010001020002000000) ⟨5, by decide⟩ ⟨2, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_228_20) (branchNode_ok (R := 0x100000000000100010003) (B := 0x10001040400010001020002000000) (R1 := 0x900000000000100010003) (B1 := 0x10001040c00010001020002000000) ⟨5, by decide⟩ ⟨3, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_228_21) (branchNode_ok (R := 0x100000000000100010003) (B := 0x10001040c00010001020002000000) (R1 := 0x100000000000101010003) (B1 := 0x10001040c00010001020003000000) ⟨1, by decide⟩ ⟨8, by decide⟩ (by decide +kernel) (by decide +kernel) (branchNode_ok (R := 0x100000000000101010003) (B := 0x10001040c00010001020002000000) (R1 := 0x100000000010101010003) (B1 := 0x10001040c00010001030002000000) ⟨2, by decide⟩ ⟨8, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_228_22) (branchNode_ok (R := 0x100000000000101010003) (B := 0x10001040c00010001030002000000) (R1 := 0x100000000000301010003) (B1 := 0x10001040c00010001030202000000) ⟨2, by decide⟩ ⟨1, by decide⟩ (by decide +kernel) (by decide +kernel) (branchNode_ok (R := 0x100000000000301010003) (B := 0x10001040c00010001030002000000) (R1 := 0x10000000000030101000b) (B1 := 0x10001040c00010001030002000008) ⟨0, by decide⟩ ⟨3, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_228_23) (branchNode_ok (R := 0x100000000000301010003) (B := 0x10001040c00010001030002000008) (R1 := 0x100000000000301010403) (B1 := 0x10001040c00010001030002000408) ⟨0, by decide⟩ ⟨10, by decide⟩ (by decide +kernel) (by decide +kernel) (branchNode_ok (R := 0x100000000000301010403) (B := 0x10001040c00010001030002000008) (R1 := 0x100000000800301010403) (B1 := 0x10001040c00010001830002000008) ⟨2, by decide⟩ ⟨15, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_228_24) (branchNode_ok (R := 0x100000000000301010403) (B := 0x10001040c00010001830002000008) (R1 := 0x100000000000301014403) (B1 := 0x10001040c00010001830002004008) ⟨0, by decide⟩ ⟨14, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_228_25) (leafNode_ok raw_228_26))) (leafNode_ok raw_228_27))) (leafNode_ok raw_228_28))) (branchNode_ok (R := 0x100000000000100010003) (B := 0x10001040c00010001020003000000) (R1 := 0x80100000000000100010003) (B1 := 0x100010c0c00010001020003000000) ⟨5, by decide⟩ ⟨11, by decide⟩ (by decide +kernel) (by decide +kernel) (branchNode_ok (R := 0x80100000000000100010003) (B := 0x10001040c00010001020003000000) (R1 := 0x8010000000000010001000b) (B1 := 0x10001040c00010001020003000008) ⟨0, by decide⟩ ⟨3, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_228_29) (leafNode_ok raw_228_30)) (branchNode_ok (R := 0x100000000000100010003) (B := 0x100010c0c00010001020003000000) (R1 := 0x100000000000300010003) (B1 := 0x100010c0c00010001020203000000) ⟨2, by decide⟩ ⟨1, by decide⟩ (by decide +kernel) (by decide +kernel) (branchNode_ok (R := 0x100000000000300010003) (B := 0x100010c0c00010001020003000000) (R1 := 0x100000000040300010003) (B1 := 0x100010c0c00010001060003000000) ⟨2, by decide⟩ ⟨10, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_228_31) (branchNode_ok (R := 0x100000000000300010003) (B := 0x100010c0c00010001060003000000) (R1 := 0x10000000000030001000b) (B1 := 0x100010c0c00010001060003000008) ⟨0, by decide⟩ ⟨3, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_228_32) (leafNode_ok raw_228_33))) (branchNode_ok (R := 0x100000000000100010003) (B := 0x100010c0c00010001020203000000) (R1 := 0x100000000000108010003) (B1 := 0x100010c0c0001000102020b000000) ⟨1, by decide⟩ ⟨11, by decide⟩ (by decide +kernel) (by decide +kernel) (branchNode_ok (R := 0x100000000000108010003) (B := 0x100010c0c00010001020203000000) (R1 := 0x100000000000108010403) (B1 := 0x100010c0c00010001020203000400) ⟨0, by decide⟩ ⟨10, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_228_34) (branchNode_ok (R := 0x100000000000108010003) (B := 0x100010c0c00010001020203000400) (R1 := 0x100000000000118010003) (B1 := 0x100010c0c00010001020213000400) ⟨1, by decide⟩ ⟨12, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_228_35) (branchNode_ok (R := 0x100000000000108010003) (B := 0x100010c0c00010001020213000400) (R1 := 0x100000000000108010007) (B1 := 0x100010c0c00010001020213000404) ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide +kernel) (by decide +kernel) (branchNode_ok (R := 0x100000000000108010007) (B := 0x100010c0c00010001020213000400) (R1 := 0x100000000000108010047) (B1 := 0x100010c0c00010001020213000440) ⟨0, by decide⟩ ⟨6, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_228_36) (leafNode_ok raw_228_37)) (leafNode_ok raw_228_38)))) (branchNode_ok (R := 0x100000000000100010003) (B := 0x100010c0c0001000102020b000000) (R1 := 0x10000000000010001000b) (B1 := 0x100010c0c0001000102020b000008) ⟨0, by decide⟩ ⟨3, by decide⟩ (by decide +kernel) (by decide +kernel) (branchNode_ok (R := 0x10000000000010001000b) (B := 0x100010c0c0001000102020b000000) (R1 := 0x10000000004010001000b) (B1 := 0x100010c0c0001000106020b000000) ⟨2, by decide⟩ ⟨10, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_228_39) (branchNode_ok (R := 0x10000000000010001000b) (B := 0x100010c0c0001000106020b000000) (R1 := 0x10000000001010001000b) (B1 := 0x100010c0c0001000107020b000000) ⟨2, by decide⟩ ⟨8, by decide⟩ (by decide +kernel) (by decide +kernel) (branchNode_ok (R := 0x10000000001010001000b) (B := 0x100010c0c0001000106020b000000) (R1 := 0x10000000001010001800b) (B1 := 0x100010c0c0001000106020b008000) ⟨0, by decide⟩ ⟨15, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_228_40) (branchNode_ok (R := 0x10000000001010001000b) (B := 0x100010c0c0001000106020b008000) (R1 := 0x10000000001018001000b) (B1 := 0x100010c0c0001000106028b008000) ⟨1, by decide⟩ ⟨15, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_228_41) (leafNode_ok raw_228_42))) (leafNode_ok raw_228_43))) (branchNode_ok (R := 0x100000000000100010003) (B := 0x100010c0c0001000102020b000008) (R1 := 0x100000000040100010003) (B1 := 0x100010c0c0001000106020b000008) ⟨2, by decide⟩ ⟨10, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_228_44) (branchNode_ok (R := 0x100000000000100010003) (B := 0x100010c0c0001000106020b000008) (R1 := 0x100000000000100010403) (B1 := 0x100010c0c0001000106020b000408) ⟨0, by decide⟩ ⟨10, by decide⟩ (by decide +kernel) (by decide +kernel) (branchNode_ok (R := 0x100000000000100010403) (B := 0x100010c0c0001000106020b000008) (R1 := 0x100000000010100010403) (B1 := 0x100010c0c0001000107020b000008) ⟨2, by decide⟩ ⟨8, by decide⟩ (by decide +kernel) (by decide +kernel) (branchNode_ok (R := 0x100000000010100010403) (B := 0x100010c0c0001000106020b000008) (R1 := 0x100000000010180010403) (B1 := 0x100010c0c0001000106028b000008) ⟨1, by decide⟩ ⟨15, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_228_45) (branchNode_ok (R := 0x100000000010100010403) (B := 0x100010c0c0001000106028b000008) (R1 := 0x100000000010100014403) (B1 := 0x100010c0c0001000106028b004008) ⟨0, by decide⟩ ⟨14, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_228_46) (branchNode_ok (R := 0x100000000010100010403) (B := 0x100010c0c0001000106028b004008) (R1 := 0x100000000210100010403) (B1 := 0x100010c0c0001000126028b004008) ⟨2, by decide⟩ ⟨13, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_228_47) (leafNode_ok raw_228_48)))) (leafNode_ok raw_228_49)) (leafNode_ok raw_228_50))))))))))))) (branchNode_ok (R := 0x100000000000100010001) (B := 0x10001000000010001000000000002) (R1 := 0x20100000000000100010001) (B1 := 0x10001020000010001000000000002) ⟨5, by decide⟩ ⟨9, by decide⟩ (by decide +kernel) (by decide +kernel) (branchNode_ok (R := 0x20100000000000100010001) (B := 0x10001000000010001000000000002) (R1 := 0x20500000000000100010001) (B1 := 0x10001000400010001000000000002) ⟨5, by decide⟩ ⟨2, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_228_51) (branchNode_ok (R := 0x20100000000000100010001) (B := 0x10001000400010001000000000002) (R1 := 0x60100000000000100010001) (B1 := 0x10001040400010001000000000002) ⟨5, by decide⟩ ⟨10, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_228_52) (branchNode_ok (R := 0x20100000000000100010001) (B := 0x10001040400010001000000000002) (R1 := 0x20100000000000100010005) (B1 := 0x10001040400010001000000000006) ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_228_53) (leafNode_ok raw_228_54)))) (branchNode_ok (R := 0x100000000000100010001) (B := 0x10001020000010001000000000002) (R1 := 0x40100000000000100010001) (B1 := 0x10001060000010001000000000002) ⟨5, by decide⟩ ⟨10, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_228_55) (branchNode_ok (R := 0x100000000000100010001) (B := 0x10001060000010001000000000002) (R1 := 0x500000000000100010001) (B1 := 0x10001060400010001000000000002) ⟨5, by decide⟩ ⟨2, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_228_56) (branchNode_ok (R := 0x100000000000100010001) (B := 0x10001060400010001000000000002) (R1 := 0x900000000000100010001) (B1 := 0x10001060c00010001000000000002) ⟨5, by decide⟩ ⟨3, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_228_57) (branchNode_ok (R := 0x100000000000100010001) (B := 0x10001060c00010001000000000002) (R1 := 0x100000000000101010001) (B1 := 0x10001060c00010001000001000002) ⟨1, by decide⟩ ⟨8, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_228_58) (branchNode_ok (R := 0x100000000000100010001) (B := 0x10001060c00010001000001000002) (R1 := 0x100000000000108010001) (B1 := 0x10001060c00010001000009000002) ⟨1, by decide⟩ ⟨11, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_228_59) (branchNode_ok (R := 0x100000000000100010001) (B := 0x10001060c00010001000009000002) (R1 := 0x100000000000100010201) (B1 := 0x10001060c00010001000009000202) ⟨0, by decide⟩ ⟨9, by decide⟩ (by decide +kernel) (by decide +kernel) (branchNode_ok (R := 0x100000000000100010201) (B := 0x10001060c00010001000009000002) (R1 := 0x100000000020100010201) (B1 := 0x10001060c00010001020009000002) ⟨2, by decide⟩ ⟨9, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_228_60) (branchNode_ok (R := 0x100000000000100010201) (B := 0x10001060c00010001020009000002) (R1 := 0x100000000040100010201) (B1 := 0x10001060c00010001060009000002) ⟨2, by decide⟩ ⟨10, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_228_61) (branchNode_ok (R := 0x100000000000100010201) (B := 0x10001060c00010001060009000002) (R1 := 0x100000000080100010201) (B1 := 0x10001060c000100010e0009000002) ⟨2, by decide⟩ ⟨11, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_228_62) (leafNode_ok raw_228_63)))) (branchNode_ok (R := 0x100000000000100010001) (B := 0x10001060c00010001000009000202) (R1 := 0x100000000010100010001) (B1 := 0x10001060c00010001010009000202) ⟨2, by decide⟩ ⟨8, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_228_64) (branchNode_ok (R := 0x100000000000100010001) (B := 0x10001060c00010001010009000202) (R1 := 0x100000000000900010001) (B1 := 0x10001060c00010001010809000202) ⟨2, by decide⟩ ⟨3, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_228_65) (branchNode_ok (R := 0x100000000000100010001) (B := 0x10001060c00010001010809000202) (R1 := 0x100000000000104010001) (B1 := 0x10001060c0001000101080d000202) ⟨1, by decide⟩ ⟨10, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_228_66) (branchNode_ok (R := 0x100000000000100010001) (B := 0x10001060c0001000101080d000202) (R1 := 0x100000000080100010001) (B1 := 0x10001060c0001000109080d000202) ⟨2, by decide⟩ ⟨11, by decide⟩ (by decide +kernel) (by decide +kernel) (branchNode_ok (R := 0x100000000080100010001) (B := 0x10001060c0001000101080d000202) (R1 := 0x100000000080100030001) (B1 := 0x10001060c0001000101080d020202) ⟨1, by decide⟩ ⟨1, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_228_67) (leafNode_ok raw_228_68)) (branchNode_ok (R := 0x100000000000100010001) (B := 0x10001060c0001000109080d000202) (R1 := 0x100000000000100010401) (B1 := 0x10001060c0001000109080d000602) ⟨0, by decide⟩ ⟨10, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_228_69) (branchNode_ok (R := 0x100000000000100010001) (B := 0x10001060c0001000109080d000602) (R1 := 0x100000000000100010801) (B1 := 0x10001060c0001000109080d000e02) ⟨0, by decide⟩ ⟨11, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_228_70) (leafNode_ok raw_228_71)))))))))))))))

private def V1_232 : Nat := 0x115055717770177377f177f7f7f00173f7f1f7f7fff077f7fff3fff7fff
private def VJ_232 : Nat := 0x115055717770177377f177f7f7f00173f7f1f7f7fff077f7fff3fff7fff
private def IR_232 : Nat := 0x10000000100010001
private def IB_232 : Nat := 0x10001000100000001000000000000
private theorem meta_232 : checkColMeta 232 V1_232 VJ_232 IR_232 IB_232 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_232_0 : (checkPacked V1_232 VJ_232 8 128 255 255 254 0x1010000010100010001 0x10001000100000001000000000000 (.mk 0 0 [0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_232_1 : (checkPacked V1_232 VJ_232 8 128 255 255 254 0x1010000080100010001 0x10001000100000001010000000000 (.mk 0 0 [0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_232_2 : (checkPacked V1_232 VJ_232 8 128 255 255 254 0x9010000000100010001 0x10001000100000001090000000000 (.mk 0 0 [0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_232_3 : (checkPacked V1_232 VJ_232 8 128 255 255 254 0x1010000000108010801 0x10001000108000001090000000000 (.mk 0 0 [0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_232_4 : (checkPacked V1_232 VJ_232 8 128 255 255 254 0x1010000000100090801 0x10001000108000001090008000000 (.mk 0 0 [0x62005200760065005500251534002f003d3c0000005300720062005234082b, 0x63005400045200530037340035390f23262a0000000000000032003300726353, 0x521372007300630055003634000432252f0000000000000000322225, 0x1253620063150073565200540038003700763400363213070000, 0x15006352730016650075344300546462006a00533c003832000000, 0x3655003539003d0077575200530067340b132700000000347300000000000000, 0x757200737b3c0030003808000000000000000000006263005422001232003700, 0x6400650072226300680058000000000000000000520035050400743433003200, 0x4300530075006600520036063422000000000000006200520023007555040074, 0x6323006212180000123e003d3c24102800000000000000000004730072620063, 0x2300620052000052003278002e133a00007200620052161f000e000000000052, 0x3200740054620063730072330052000000000063120033003253, 0x7200620052322d1f3b13000000000000007252007515730074005434001200, 0x62320052007400537b007605000000003300325300526200726f1d0000, 0x5200530000000063520053007200623200000000723200526200630053007500, 0x630072520062120056005300362600000000007300336300720062320012, 0x630033003243005300526200643400247400727339000000, 0x170046121526003e003d3c000000000052005332003300627312007245000d13, 0x1200000000000000005300520f3b001707252327000000000000533300620052, 0x5300523200])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_232_5 : (checkPacked V1_232 VJ_232 8 128 255 255 254 0x1010000000100050801 0x10001000108000001090008080000 (.mk 0 0 [0x53330062003215120025000434003f005700520036392630, 0x5300726200520057000053007200524000161d2726002f283e3c, 0x515005323172600000000000000006255327300720056001626005325233d00, 0x330072120032620064003400730063564e230000000000000062005232450035, 0x15055512730033006300530000000072003254007400736300536600000000, 0x6c006b0063005f1d002d00163f00404d1f000000000000000052320054000665, 0x6333006232001252004400255500530035000000000000120066520056462500, 0x8000000000000633300625212003255005300005300720052000000000000, 0x620052323a00362800120d0000121d0017000000000052320012002505005333, 0x320012553900530035003f3b2523000000000000000400237363007200, 0x400730052630072006232005300652300330d002e272600000000, 0x7200623258000052001236000000005332003300720012625f005960340016, 0x1200000000120053320033630072006200000063530072006256000000005312, 0x53007200120062520000])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_232_6 : (checkPacked V1_232 VJ_232 8 128 255 255 254 0x1010000000100010801 0x100010001080000010900080c0000 (.mk 0 0 [0x5300527200122f00000000000000000564630053007200625400331273523808, 0x54437400646200630075005325343b391b0077271a0000000000736200634300, 0x7362006343005333120072320052000000000000000000320045737200, 0x250015643443003312630573620000126a0067570000000000, 0x250500745443005332123300347300720052005837004562000000, 0x280040390015000000000063005343003300327200620052731f000000000000, 0x540032620063005343003372003774006425347300120035000012, 0x753d3c000073005300652f0000000000326300530062733900780000000000, 0x43003312007200326200526d261a002e1d000000000072520012006232550053, 0x5312007200620058007500000000534300620052003272201f000000000053, 0x7200620032550053256300000000000000005434006343520032006405003373, 0x6333270036003200000072730000000000000000000000643473435200331200, 0x645200544332003300720062550053006534000000006200])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_232_7 : (checkPacked V1_232 VJ_232 8 128 255 255 254 0x1010000000100010009 0x10001000108000001090000000800 (.mk 0 0 [0x3300000000340032005800373a003f332500000000530072006200523233182b, 0x2200403900371b1f23262a0000000000000000656454007263006253005234, 0x5339183c322f00000000520053333200000000000000535200251500543432, 0x5302000000006352005300720062330000000000005273430003001402005434, 0x223400360d00771b0327000000000062003300523473000000020000005600, 0x337200320002160038086252004700750063005300000000530052020072, 0x58003800000000000052003200551500757200737b00383c0030180000000000, 0x3200342200000000000000000064546353007200623200232200070035343300, 0x3300230373450055006200527a00781d26242028000000000033007200625200, 0x582705001503000000000073007225003532001e003d003639000000000000, 0x527200741d03003d3a0000000000000000000000526200643432330023730072, 0x725200620000005300620052322d005c5e003f003e33000000005300623200, 0x5b00380074006300000000000054344300537300720062005232000000000063, 0x6200325200537302007245001d03000000000072005262320002005c7a007b00, 0x3200337263006200520076007407004602052600000000003300, 0x47006300530075000000000034007300536200520063320033722425232700, 0x343200026252])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_232_8 : (checkPacked V1_232 VJ_232 8 128 255 255 254 0x1010000000100010005 0x10001000108000001090000000808 (.mk 0 0 [0x4473006362007200520255005300353300363a000523171b2630, 0x5300720037006200520076004600000000330032720062005274000000, 0x200445200530035005433003d3a00371b1500142d0a230726, 0x73007232000000000000004400143200633352006272007300672700533d, 0x5300000000720002620053320052390000027728273d003500343b002d0d00, 0x2300000000000000000000000000006444730063003202007252006225550054, 0x1400733200020063007200625200530075255d4d005c34353b, 0x530072006252000014007300630072006232250000625f0059603f00401d00, 0x5c007400640057005300006300720062000002000000000000540073026334, 0x60d1f000000000002730072005200686c00692800063f00000032020072007a, 0x727c007700576700000000007300636200530052020072007533006600360034, 0x320033730072006279006f000000000053250200050062005272770000007300, 0x1400530052000000005332003300560054003700665500140000000000340014, 0x18006600000000000000005400340063003373020072623225440045000500, 0x52020017003400573a00360035390018000000320200630053000000326256, 0x523234000002530077003f00353b0d2700000000000000001473005333007232, 0x723200620002522800000000625232000239006b005b153300000000720062, 0x7600630075720002070000520000000000000064005400730063726252000000, 0x536223320033005500764400540052721b0f281d0000000074005332003700, 0x625200322300740064005700535e3a00353c3b0036000000000000, 0x6200640063005300750014731f79230000000052003200560036003533000000, 0x3200337200000033003272000000000000000000053433520032000200445525, 0x63520053])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_232_9 : (checkPacked V1_232 VJ_232 8 128 255 255 254 0x1010000000100010001 0x1000100010800000109000000080c (.mk 0 0 [0x725200630273680a0000000000000034023300324300537200620052732f18, 0x4d007b0028330000000000620243007200523200543d1f003f00353b00000000, 0x200250015000564005400637372005256003e005c0036323a004000, 0x5400720062730053006545153400353300320000020000520000000000, 0x322e003d3a1d0000000054320034007200620052730063005300752f00000000, 0x320052000262006434005400533e00000000006343005300620052020072, 0x3352003443006300620032020074005373007200584e1e00003200025c0000, 0x4543006300530075005400320000000000526434005400372600000000000054, 0x720062005274732e000000620054730052000000000000647300725202006200, 0x523200437302007200620056005300753d0a0000000000000063430053320033, 0x7252006200027300740045570054005300672700360000000000000000645463, 0x7200730074005400520068000000000000])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_232_10 : (checkPacked V1_232 VJ_232 8 128 255 255 254 0x8010000010100010001 0x10001000101000001000000000000 (.mk 0 0 [0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_232_11 : (checkPacked V1_232 VJ_232 8 128 255 255 254 0x8010000040100010001 0x10001000101000001010000000000 (.mk 0 0 [0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_232_12 : (checkPacked V1_232 VJ_232 8 128 255 255 254 0xc010000000100010001 0x10001000101000001050000000000 (.mk 0 0 [0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_232_13 : (checkPacked V1_232 VJ_232 8 128 255 255 254 0x8010000080100010001 0x10001000105000001050000000000 (.mk 0 0 [0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_232_14 : (checkPacked V1_232 VJ_232 8 128 255 255 254 0x8010000000100010101 0x100010001050000010d0000000000 (.mk 0 0 [0x7800730055000000000300720062320012520053480000523639003e0e272328, 0x5700800076167700000000521253006400540073000012006300001268005400, 0x5300350015554504630000000063006200327200555300685800003267000032, 0x646333007200625e0000126700001256570000000000000000521200, 0x74006405002533630072003200623600000000333200520072630064006244, 0x5600007200520032704600001266620000000000000000151200340035730003, 0x7858005400520068060005100000007200520032000000003200520075760036, 0x730063620053000325743200343312003a00383c00, 0x523200000000005333000300621200520032570048003d00373a003639003505, 0x53000372001200547500486800000000000400731200530072006200, 0x3462006332003300720300000000000000003352003200540003731562651278, 0x73720012620063005700000000000036002606001574620012634d0400000000, 0x3600260016064400647200327362657400000000000000003574330034326400, 0x6434003512000553035a0054005b003e003733003d3a04000000000000000000, 0x34007263006200520032120033000052003200000000000000005500, 0x72320000000000000000000072625300520004033200123925232716003505, 0x36390004003f00353b2327150000000000000000000300522574636200643423, 0xf00000000000000000000000000122500644433003462006353005256323a00, 0x441200736200635300760066005500043400360600162600000000042312, 0x300236200520055582532004500383c00353b00360000000000, 0x645300547533000000000000006352005372343200353b23001618001e1a0000, 0x7200620052120003333200340073000000000000000300723200526200, 0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_232_15 : (checkPacked V1_232 VJ_232 8 128 255 255 254 0x8010000000100010001 0x100010001050000010d0000000100 (.mk 0 0 [0x601f00174000000000006302007200620032005300750016253435203b272328, 0x5255250000325900000053007232005200000000005363006225720000027b00, 0x363f000f003d0073003300000000000000340014130200733200336300720062, 0x36001645000000000000000044341300145300720200630062320000025f00, 0x48000000000000000054620063001302007232003400735300521400570017, 0x5500000000000063620052530078250064005434000000000253005256006739, 0x3a00781600150520000000001400130062020072005200660036006326007300, 0x263200335225000645006500646300530062025534003500370036, 0x130574006400540077001500650055254d1d00483c00363a0000000000000000, 0x5453007200521600156900682514003f33003d00000000000000000000320200, 0x5313007200620052000000000000000000450062320035020074346300, 0x61417004407002532003d00363a15003f00353b000000005300720062005202, 0x235e0000002332565552005b0500000000000000005300231300720062005200, 0x63006233007236320034000002602500000000000000001302143332003425, 0x3e3c0038003432000000000000000073001363332362320255000000000000, 0x34000000230002550000000000000000006333620053001323007244020014, 0x20023005226050015])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_232_16 : (checkPacked V1_232 VJ_232 8 128 255 255 254 0x10000020100010001 0x10001000109000001000000000000 (.mk 0 0 [0x35005400630062420052730053723407002f1f001d03001a000a004300120002, 0x55730053001868587c0078006300773472000000000000000055451500, 0x74007300530067720000006200520063721734003f002f0f000d000000000000, 0x356200320600450076])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_232_17 : (checkPacked V1_232 VJ_232 8 128 255 255 254 0x90000010100010001 0x10001000109000001020000000000 (.mk 0 0 [0x3500057262005200573300380053170016003774320700301503001900090043, 0x32002500636500757900360064062d00780076720000000000000000, 0x64003472007362006300525700537432170030050000000000333200, 0x740073005333003437003900780038006700767232000000])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_232_18 : (checkPacked V1_232 VJ_232 8 128 255 255 254 0x90000000100030003 0x10001000109000001030000000000 (.mk 0 0 [0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_232_19 : (checkPacked V1_232 VJ_232 8 128 255 255 254 0x90000000302010003 0x10001000109000001030000020000 (.mk 0 0 [0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_232_20 : (checkPacked V1_232 VJ_232 8 128 255 255 254 0x90000000301010003 0x10001000109000001030002020000 (.mk 0 0 [0x4363007200620052001d001000535f0017261f0078001e003925323d0b3c28, 0x734300130063007252006200560034332348000000000000000033, 0x521d00781600150f0000000016005300527425001500620064005400343e00, 0x5472006343005300620052000000005300330072320034007300557400130062, 0x10053a0000130072006200322f0a00006218005c0068580078231e0000000000, 0x347262003273430063000000000000320034644372730000320063, 0x13005327003200393a6905000000006362005333003200000063007200623200, 0x6400622645006000525f00555e320078000000000000000000725200734300, 0x5d27690064000000000000000000007300336300725443001300340053230025, 0x5200000000000000007473634300135200720062005600550033230600164d, 0x53003725005400072600343e0000000000635300720062005232332f00000000, 0x52006d5f007c005c0039007826323d00000000730072006200060015003500, 0x34006333480000000000000000000073620053337400540005230300160055, 0x36060000000000007215737900740064233f0000000043000300725200620056, 0x3262005300520077006400543a00590078250015230000322e005c00185e00, 0x330032725303006545005200552300622500005218007800155e000000000000, 0x5200630053332300720032000000230300720052000000000000000063, 0x38003e003f3c0000000000325500757400720056000032620078260064005400, 0x155e003632001e3b001300032f00000000000062006300530013235225006433, 0x332372006274000545005247001700551f001d000f00, 0x1600060025001300624500343574001500550078007900593200525600, 0x7473720062007756000300581600133200000000])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_232_21 : (checkPacked V1_232 VJ_232 8 128 255 255 254 0x90000000300010003 0x10001000109000001030003020000 (.mk 0 0 [0x5300625200720074233f000000005300720062320052332e0000322d0f, 0x62006352005333003400000053007200520032620064006300573a0a1f00, 0x68003606002f28000000002300325200620074006400530072790057000000, 0x657400636200647200731500353400784558330032005500540052, 0x63005c0000530072006200520000620063006400573a003639270000000000, 0x336400740062521555005300770037760075730072000000003262005200666a, 0x6300070045333c00363a0a2527002f0800000000000000000000000534633200, 0x53003533003639000523171b2600000000000000000053720052007300326200, 0x52007600000033006200520032740000000000000063007200625200065500, 0x53007200620037])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_232_22 : (checkPacked V1_232 VJ_232 8 128 255 255 254 0x90000000100010003 0x10001000109000001030200020000 (.mk 0 0 [0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_232_23 : (checkPacked V1_232 VJ_232 8 128 255 255 254 0xd0000000100010001 0x10001000109000001030000000002 (.mk 0 0 [0x52620063007700533d00000000630053720062005273003300322f233c2822, 0x6700772700000063005300720062524800000000000074006433320054730072, 0x25343300720032005373007d74007900785876006606005400520005, 0x263b3a0036003539007700000500000000735200330072003205680000000000, 0x6700770054005274330000000000000000005300323400336300620025560052, 0x7200520066260064005400000000000000003200550035005357005d0c620064, 0x63003300620032740053720052732000000000003200236200057300, 0x6300537200627300233200522d0036253a270000006252380000320e003d3c00, 0x53743332390005002f00770000000073620063007200520000520000000000, 0x720062005215230034])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_232_24 : (checkPacked V1_232 VJ_232 8 128 255 255 254 0x90000000108010001 0x10001000109040001030000000002 (.mk 0 0 [0x3400322200740063330073007c003600533a003f003e3c1b7223240e002c002b, 0x5342006200521600762200730063000000000000000055004554003525626400, 0x330032780000000062004222320052005500640054006300000000005400, 0x630053006242730052353b000000006400423400730052006300533200332d, 0x3373006365006400540077007600000042003400633200330062005216000000, 0x3200000000630062005300334200327300520000000000002500740042323400, 0x52720000000000000000457300740025003765003500647234173300160000, 0x3342730053720600196800782428002f23220000000000733200334200620063, 0x3d005c0055003e3c000000000000550035451500257400537300000000006300, 0x334200322e000000000000256200640063733442480000006200427300160063, 0x51500720075657462006473000000000064345333003200730062666a000000, 0x723c3a0000630000003300720032620000000000000000334200320063004500, 0x63730053742e08000000000000000000005400534200620052053473006333, 0x4200327200730055006300575e007c005c3c33003d273a3900000000720055, 0x63000715000000007300624200630032720024005300520000000000000052, 0x3500150054720500000000000000000064005400340053522462004272007337, 0x650045256300536200520042007400643473333200, 0x550053003533003800371700167432])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_232_25 : (checkPacked V1_232 VJ_232 8 128 255 255 254 0x90000000100010201 0x10001000109040001030008000002 (.mk 0 0 [0x640054633342005300620052003400323c3a0078721e000d232722, 0x34520054003200730053006200656800003267000042353b0076007872000000, 0x74])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_232_26 : (checkPacked V1_232 VJ_232 8 128 255 255 254 0x90000080100010001 0x10001000109040001030008000202 (.mk 0 0 [0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_232_27 : (checkPacked V1_232 VJ_232 8 128 255 255 254 0x90000040100010001 0x100010001090400010b0008000202 (.mk 0 0 [0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_232_28 : (checkPacked V1_232 VJ_232 8 128 255 255 254 0x90000000101010001 0x100010001090400010f0008000202 (.mk 0 0 [0x7b005b006500530f000042353b23000063006200520032100000347800777415, 0x2f002e2300000000520042000000620052050065006400540053000000327200, 0x634233006200520074770076005325167500733c0078003f723200173b00, 0x640054630062005228007300530067262472000000000000000000, 0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_232_29 : (checkPacked V1_232 VJ_232 8 128 255 255 254 0x90000000100010101 0x100010001090400010f0009000202 (.mk 0 0 [0x7233006200527300030032122f231b000000007200625200420053323e3c28, 0x74007300550063320052005b5f00540078007b001d27333d0000000000640053, 0x55735d006400540048001a7a3a3900000073331f000000000000000042001272, 0x627200325700000072006212555e000000000000003352006200326300031200, 0x520078007e002e4e0000123226000000520032123b4700000062125c000000, 0x6300320000120000000000000000640054003473003363537200620003120015, 0x55250500000052005333004200000052120000000000720052621200345300, 0x330042003f00540078000e003d00000000000000537200624200120052030073, 0x72006242001200573300522f000000000000530032000362005212005500645e, 0x2300531200720062260000726800175f00520078273d00000000006300530032, 0x327200550074530000625a122316000000006300720062521248000000000000, 0x1200535500350052004626005400000052004200327200000000130062005200, 0x721266005c6a00780055580054005200680000006300620052740500000000, 0x7800640054000000000000000000003300130032632300257462006412730000, 0x52730003122f0000000000006300537242001200332300326200005268002f00, 0x32120034005700550052560c33003e003d3c0000000000000074326362005300, 0x3a00180005270000121d00200078000000000000000000730013236200633753, 0x3223251200050000000000007200730052420055006300120032793b00350036, 0x3433230013000300321200000052030000000000000000635200530035003474, 0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_232_30 : (checkPacked V1_232 VJ_232 8 128 255 255 254 0x90000000100010001 0x100010001090400010f0009000302 (.mk 0 0 [0x127200650056007d004d001600533d00000000531200720052323e00173c2327, 0x340012620063650055330032007472007300535e003f00673a48220000002200, 0x6300620052003277000000005333120072005200326700000000000000004200, 0x62003252780000000000000000645342003335340012002500540055001556, 0x450033357434007300327242001200250052750015050000, 0x72422200126200320052606900640054000000007400730053723200, 0x53330072120500626300643900000000000053003372420032001252220000, 0xb00363900373423070054003f26000000000000000035001500547300320052, 0x32530052153400000000000000006200220059000855005300351d, 0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_232_31 : (checkPacked V1_232 VJ_232 8 128 255 255 254 0x10000040100010001 0x10001000109080001020000000000 (.mk 0 0 [0x2])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_232_32 : (checkPacked V1_232 VJ_232 8 128 255 255 254 0x10000000100090101 0x10001000109080001060000000000 (.mk 0 0 [0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_232_33 : (checkPacked V1_232 VJ_232 8 128 255 255 254 0x10000000101010101 0x10001000109080001060000080000 (.mk 0 0 [0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_232_34 : (checkPacked V1_232 VJ_232 8 128 255 255 254 0x1000000010c010101 0x10001000109080001060001080000 (.mk 0 0 [0x5300352539001817260016233000003200230065003300550062005200761d, 0x34040052420063330032007200625500371e0075, 0x53004217001633003900004260003f005c003e3c000072006200523707002f23, 0x3639200000000000723300624200530052320000000000003462006300325200, 0x63420053330032720062000000007253006342005400623f00520078280d00, 0x73005200782833400000326f005c1f003f003e3c0000003200000000000073, 0x3300624200520053320000000074003200737200000000000063530062004272, 0x3236005400583400350038000700053300000000000073006372])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_232_35 : (checkPacked V1_232 VJ_232 8 128 255 255 254 0x10000800104010101 0x10001000109080001060009080000 (.mk 0 0 [0x52060035003223251500050000000073004300726200543400520c000e391f48, 0x3300230012033900000000000000000000000000036273741200043400723300, 0x5734323001200330058005400523b0038341d0040000d00351a000000320034, 0x633200230062727300520000000000000000000062320042257200, 0x62005200380004000042001200000000000063530043006216563300520036, 0x630072325333])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_232_36 : (checkPacked V1_232 VJ_232 8 128 255 255 254 0x10880000104010101 0x10001000109080001860009080000 (.mk 0 0 [0x5520002f002e23120000000052120064006200001278001f0059005827051008, 0x7200520074620300730063002500000000030063007200625434005200, 0x45003500255352005442003473006317740058002e2300005200, 0x7255230052160036660065456800000000621200332358050048280018000000, 0x2342001200540052005500681e39000012000000000000000043003312000300, 0x6200520072001273331f0000000052000000000000720073030063004333, 0x535212004225720005040043236a006d005800480065456800781d0000, 0x6534795900184500550000000000007212000300527b60005b00590000000000, 0x6200030053005234170018200000522f00000000000000000063030072740075, 0x7a005a00000000005212007279007400684d005b3b1a000000006343007200, 0x6300720033530062005200761612007400730000001200720052006800757b, 0x62006300531600757300000000])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_232_37 : (checkPacked V1_232 VJ_232 8 128 255 255 254 0x10800000104012101 0x10001000109080081860009080000 (.mk 0 0 [0x523d1a0c00000000620054005332332e0000000000630062724200123300521f, 0x1200620063670400650064005400777a00781d000000634300530072006200, 0x32003373120063007200680076003500537a0018007500000000000052003242, 0x63530062724200523e2700000000000000000000740064620054005234044300, 0x6200180073006323370036003d39007656005500520066260300000000007300, 0x12005200550045007300635456003500362315000000000000007242001200, 0xd00473400000000005404006200730063420053005232000000000033720032, 0x63430053120072006200523d391e28000000230032000023003200121a003d00, 0x5534005300421a0035003a00767a000000003372003200620052127500000000, 0x520055724200120064006200165d34005400780000000000000032, 0x530062724200120052392800540400322634003300000000635200537200, 0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_232_38 : (checkPacked V1_232 VJ_232 8 128 255 255 254 0x10800000104010101 0x10001000109080081860009082000 (.mk 0 0 [0x3a20002f23000000000000540472007300036200630052254039120000521f3f, 0x5500000000000000000000434515630003050025047300740072620054340052, 0x7343000362007200530006006300660077270007102600000000630072006252, 0x630064007200625200530037005427264300030000000000000000, 0x3526d005a570000000000006305002500640054530062427200523718041a00, 0x36390008230000625800782800000000000000057400640054634200534300, 0x625200264300034200532500542300000000000053005242030072, 0x53007200625239282600000042005300350054006272000000420072000000, 0x6232005443000300531a3e000000000000000003420012740400640554006555, 0x2300337700646737007600660656000000000053004333231a365f0000000000, 0x3700000000620342001200321f00000000000000000300724232001200620063, 0x53330062420012000000000000630055006423160400740076006600170034, 0x1027000000000042003200120062006325530015230000000000250003007263, 0x7200623252000000000003423200120054006372006200520078007b005b3b, 0x4200120062320000000003123200420066006434000032770000720062540000, 0x400733303420012004300540052003223250005585e000000000000530072, 0x3004200231a00545800561f062700000000001216007677000000000000, 0x4300031200234700172537000700350052005d004a0057560040390000, 0x1200000000000000740072620064730003120004080052005748000012000000, 0x5545003539003734000300000000000000000054630053327200743473330052, 0x53430033000574006454722342001200520032560036, 0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_232_39 : (checkPacked V1_232 VJ_232 8 128 255 255 254 0x10000000104010101 0x10001000109080801860009080000 (.mk 0 0 [0x420064006200520000006200425200127660007b342628002f002d002e005b27, 0x3312230003520042007200620000000000000032534300030063003372230055, 0x630300125200720062005600530042360006000500320000000000, 0x330032520000007200524200120033])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_232_40 : (checkPacked V1_232 VJ_232 8 128 255 255 254 0x10000800100010101 0x10001000109080001060005080000 (.mk 0 0 [0x33003213002373004300726200543b003539003800523400360042, 0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_232_41 : (checkPacked V1_232 VJ_232 8 128 255 255 254 0x10000000100210101 0x10001000109080001860005080000 (.mk 0 0 [0x53005800596a006e000000007362005500350400740072005265071e39003e0e, 0x65130074007300320000720052003200000000007242001200625404006400, 0x540463007342005300523313006272000000000053330072005262, 0x7600350015007375006700566612000000000063420053330062720052000000, 0x631372003200730005625600360052183923083c000000000800535500, 0x3e00000000000000530032430033001304007473007262005a00360052000000, 0x6245005434533300520000000000000063005332006272007434730052334300, 0x683a00000000730033430053630013007252005a000052363923000000000000, 0x53430033001300720062000000000053430033001300326273007200, 0x13630062540072005226000000000032005434001500455300720052006833, 0x53682800000042325a0078720000326e00005273003f0036063c231300000000, 0x6600670076000000320000000000630033620032534200000000633300524200, 0x634200620076005433005228720000007300527200000000040073005372, 0x520053005400660064006300757300000000])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_232_42 : (checkPacked V1_232 VJ_232 8 128 255 255 254 0x10000000100010101 0x10001000109080001860005280000 (.mk 0 0 [0x320052004262006300000013120072006257003e005b4b5f253d1e083c, 0x626800670057720032772300000000000012003200136300530062005272007d, 0x120000000000007252003212007300136300620065687c006757000000006300, 0x52003200120000000000001213003300727c00520036370032620600000062, 0x355400636200643400522500150032720073743343003e00000000726242, 0x746473007200131253005463005200683300000000000000, 0x733243330023001363007200620056004645150025006010003f0004, 0x5412761e25000000000000003264120074046300625500720065050000000000, 0x63003272420012005313007300650055006200520000000052003262006400, 0x6252001232005400533d000000000052620063005300772733401d00000000, 0x45151200007200620000630072006200006300720062005800325d0000000072, 0x1300520032002373007200740018003734170036003d06, 0x136300720062524f003a0000125e000000630072006200580074340e002e27, 0x620000000000720052420032001262006300570074346000000000003312, 0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_232_43 : (checkPacked V1_232 VJ_232 8 128 255 255 254 0x10000000101010009 0x10001000109080001060000000100 (.mk 0 0 [0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_232_44 : (checkPacked V1_232 VJ_232 8 128 255 255 254 0x10000000101010c01 0x10001000109080001060000000108 (.mk 0 0 [0x625525005300350032380008003707260006233000007200520062005600650d, 0x3a0067003600353917002f230000000000000000000073005242003363007200, 0x5200740073003600380067723216201f3b000000000000000032150500533472, 0x6700757b00000000003414006342005300526276000000000063005342006200, 0x2d005b1d000000000000003300324200730053630062005214720074000032, 0x53720032000000000053003342630062005200180035003272000062005276, 0x6454624200633300530052003200160600347200730057007626000000, 0x630072620064555300543400580076003832001700350533000000000000, 0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_232_45 : (checkPacked V1_232 VJ_232 8 128 255 255 254 0x10000800101010401 0x10001000109080001060000000908 (.mk 0 0 [0x746300726400540052343200357300130220001d001e003f0f48, 0x520036553a250035001d0040163b0a0000006300620055002515000213000000, 0x7300720054005300520000000000004372006242320002005300560005005400, 0x52000000000000000000643243002363420062720015550054005273000000, 0x72006200325400520035390014000000006232004300450054730052007000, 0x64347300536333])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_232_46 : (checkPacked V1_232 VJ_232 8 128 255 255 254 0x10800000101010401 0x10001000109080001860000000908 (.mk 0 0 [0x4300723200130200630055006200520076274f26235f00602000171f001e253d, 0x200000200000000130072006202000053007200620000000000530033, 0x25f13002d254a00000200540053006200524000171f002f001e233e0000, 0x63005343007273640054005200000000000214003264007600730063005726, 0x6200320045345a5d0000000054005332332e3a131e00000000000000000074, 0x3200450054345f0000000002630064003400732300325e0000000063020072, 0x7400640000000000000064530063340054140073233b00000000630200720062, 0x73330032620052026400630053780000022f280a3a000000000063230500, 0x4563000000000000000043726242000273003300325900680048455800000000, 0x6272320042000200000000000000004332003302007200522605005300670035, 0x52320000005200320043006400530062006500580048280000000063005300, 0x217000002626056005b005200585a5e320000000000634300530200720062, 0x452514420034005d486000000000001300720200000000004302072300136700, 0x24e0000424a482f00390000000000000000002313003654005500052600, 0x200520042005533002300370000007200627300630053001300524f, 0x530043020013007200420035143300340052370016005800250062, 0x7672007a005818000000000062004200540063330023270026004534005200, 0x2f23000002400000000000000000000000454300135200332325005302551674, 0x53521302007300720062005600462679007c005a3a16000002, 0x7200623556003358000000020064004500532500620015003300725a5d2600, 0x535202130015003300393614005b00560062000002757b007200000000001302, 0x674d007400000000524200021400530000001352000000330200000000000063, 0x7200625500730053001625130000025b00000000000000026213007200330064, 0x154300535500541400000000000063520200])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_232_47 : (checkPacked V1_232 VJ_232 8 128 255 255 254 0x10000000101010401 0x10001000109080801860000000908 (.mk 0 0 [0x6500720062000000000200620073006332003323582728002e00592026002d, 0x634300320074554500530065007200620254003a230000000000237302007455, 0x520032720042007300632700340057602800000000000000000000735200, 0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_232_48 : (checkPacked V1_232 VJ_232 8 128 255 255 254 0x10000000101010001 0x10001000109080001060000000508 (.mk 0 0 [0x3e3a006e1e060000000000000332004300720062005600463325002300353b30, 0x5300620052004272000200007200730052000000026200430064006300725e00, 0x625a3c283b230000000000620063004323260005250034001d00563602000000, 0x1400740054623400033a00000000341400730053430063000300720062520000, 0x53430033000362730072005445250034000000000000000072434525, 0x6352435400030064007200620000006232580000325960000000, 0x25734300032d0000000000000063003303720062007300153256005200380035, 0x53005232331728000000000000000000540063347200620052320045003533, 0x5254006900590000330062005276008079000000003200735333005274000000, 0x624200520032724023033b000000005453005200000000006353330072006200, 0x680018000000004200730063720052321f005a3a003600000000730063005300, 0x5232004254005333720000005300620052720000006372003200530054005200, 0x3e3a1e00000000007200520032006362006400547300330000000000000063, 0x32340046003666006500730062007800003255000032520000560063005376, 0x3003400537300720062023e3c3b0e00000000005273006202007232000000, 0x530033230003327302007200620056006d005c00393d000000000014006343, 0x1400735343000300633302007200620052322e28000000000000140063, 0x7200620052000000000002006452550072006200560063005300752500000000, 0x7300630072520062570000025960002e0036000000000300230033027300, 0x42001400000000620042540043005b0052000072006200420058007700526700, 0x1f20001d00000000000043003300030072006200526700661800360057021600, 0x50001000000000003200543300233a0062005200784528000023007200526f, 0x357434003243330003000000000574002300033a])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_232_49 : (checkPacked V1_232 VJ_232 8 128 255 255 254 0x10000000308010801 0x10001000109080001060001000100 (.mk 0 0 [0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_232_50 : (checkPacked V1_232 VJ_232 8 128 255 255 254 0x10000000304010801 0x10001000109080001060009000100 (.mk 0 0 [0x5b740064007525343b1a39000000007200624200120052003200363a2f003808, 0x264352004200330600054500127363005372003262006d00, 0x6233005242001200324505002500535747005434730000000000, 0x382f3c00000000000000000000055434723300326300530062747300000000, 0x73007500150d39003d000000000000006300433372006242005273005300323a, 0x52003373720075003534006400620032550053006525006d0000000043003312, 0x62005242726300530032000000000000000000260012001600064574, 0x4262006300537327001600640015340000])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_232_51 : (checkPacked V1_232 VJ_232 8 128 255 255 254 0x10000000302210801 0x1000100010908000106000d000100 (.mk 0 0 [0x540400726300733300624200520076005323400000423d1f39280d13, 0x62006342003200721e00007200520b00333f2300003266004f005f0036000000, 0x350074000500343300320000000400720062320000007200620052000000, 0x7200623200123a3c4f00470057003e003f0035390f23000000, 0x5200150064003433003272007839000000000000003525000434003239003872, 0x6300624200])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_232_52 : (checkPacked V1_232 VJ_232 8 128 255 255 254 0x10000000302010801 0x1000100010908000106000d200100 (.mk 0 0 [0x4600560053007725270000000032001200520053340036152d00400035391713, 0x3700000000000000000000005500450564340004720052420012633300320067, 0x52005700154b004d253d3c000000000000001254000400573400362555005300, 0x42323e00000000000042320012005272007333005300000042003262006300, 0x6e251e390000522e0d00000000000000005412340400736200635300720052, 0x34005a0700770000000000007233420012005300237300550062005200003278, 0x530067250000000000000000006333005300620032724223005259005c006b, 0x62687c00007200626000770067572300000000006252420012007200540073, 0x7500555600360052060032626700000000000000003332120072520064006563, 0x4535001200150500256300620052720032000000000000000072533300420025, 0x23000000630053007200120062523d002e000000000000000000005534420033, 0x630000006332003300720062570000625b60000000720074340063005300750d, 0x63737b00381708000032000000000000005300724200123437005200326200, 0x150534634312003373620000126a0067573c00770000000000720052003262, 0x15050054340052120033730072006843003262000073000000000000000025, 0x63005300771e002e1d3c00000072005200126200630053000000000000000025, 0x634312007200623200527400530075401f00000052006443005400, 0x5547545e006d00580048000000000000734312007200526200630053333d00, 0x75250015001700320000000000000043003300320062120072007400640057, 0x5400630062320052723400530033730000005200720062005600630053, 0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_232_53 : (checkPacked V1_232 VJ_232 8 128 255 255 254 0x10000000300010801 0x1000100010908000106000f000100 (.mk 0 0 [0x146200720032541200460052730074153a003639263013, 0x233e0000000000000000326300624200527200733300120017005325233d3c00, 0x6353006242003200731472007434005200121f00540068280017002f, 0x73005372321800000000006300533300627232001217002f0f000000000000, 0x523308001d00452f2700000000006200520072001273007439260000000074, 0x2e001628000000126300720062000000000000630053720062423200120054, 0x1400126300620052003277000000007342003300125300720052003267234e1d, 0x3312007200520066000000730033001200726300620000000000530033420054, 0x730012620072005200660063005f000000000064001473003200530062, 0x7c0076003272007a006a3700340057563900363a0000006300725200530062, 0x54005200680d1f002f28001700000000000000000000005362005242140012, 0x53120072005232000000520042003262006300530077000000006272007442, 0x630053003343005200326200640054007273390f002f2800000000, 0x4300640054340032620063005200007200620052183c390036733a00, 0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_232_54 : (checkPacked V1_232 VJ_232 8 128 255 255 254 0x10000000300010401 0x10001000109080001060001000900 (.mk 0 0 [0x54003400520055563a733900363200684800060035002833003d18, 0x7400343300430072420062005400630053170016005200757300372f00000000, 0x63437200320053330062005200737500743b27003d390d000000000000, 0x3c00000053006200527236003e3a000000000000320200630064005373000000, 0x33730200720057370034541e005c0000000033006252004302007200322e265e, 0x62003272000000000072624200520002007500150043003200000000003200, 0x200640063730053005200000000630053])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_232_55 : (checkPacked V1_232 VJ_232 8 128 255 255 254 0x10000000300010221 0x10001000109080001060001000d00 (.mk 0 0 [0x73325300632334420062003300550052007600360054721b0f281d03, 0x6400571e1400747b3900000072420052200000325a003e3a00362300000000, 0x3273005333720000720000530000000000000000630053420052003262050075, 0x5453007232005200360074340045003533000000000000000064630054420052, 0x530052620032020072333a00353b7969006400771b006f1f2300000000000000, 0x543432003373006342005300620052720000000000000000000073, 0x3e3a7900360000000000000000420063651400740052006434320033720000, 0x6353430062007300520032720057000e0080])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_232_56 : (checkPacked V1_232 VJ_232 8 128 255 255 254 0x10000000300010201 0x10001000109080001060001000d20 (.mk 0 0 [0x34006253420002000500727300637400320056005433003d3c00371b2d0703, 0x6700772700000053007200623200370027005200760000000000000000006452, 0x3400143a330036390018003700000000726300620042003a3300007200520032, 0x22e1d0000000000000000000035420002005473005253006374000500570025, 0x50052670000003300720062420002573a003639000000005300720062005233, 0x23003253020072006200520000000000624200020032003300237300722500, 0x7700576723000000000062025200630053730072007400001400730072000000, 0x6473320033630072020074686c00775700000000007333005200326200727c00, 0x320263006200000000000032000262006305007565730072000000000000, 0x251463530200050015661633003200620052720000, 0x15000500540034006343005300527200623200330037737b0718, 0x56443006300626500250215007473007278007757005600540053006700, 0x200726d0000000063430053006202007200522e003e3a1d0000000000000000, 0x63005279000d00680058007500740072007f7339000000003300520032730043, 0x54006300532700752500000000000000005400345342004300336200320002, 0x437300620200720056005300753d000072000000000000007200026200526443, 0x7400620017005600540053006727002e00360000000000000064546300325200, 0x52003202007200])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_232_57 : (checkPacked V1_232 VJ_232 8 128 255 255 254 0x10000000300010001 0x10001000109080001060001000f00 (.mk 0 0 [0x620053740075150000000000003200520054041800740200383c004605263003, 0x520054007672007428000725273f3c0000000000000054720052420002006300, 0x360026004515000506343e0000000000000000006300532342006245005500, 0x45470036545e002e06007c0055333a721508005c1f2600000000000007005256, 0x344200326473530063005400620052000000000000000042250005006300, 0x4500356454005242003233003400630053622500000000, 0x620057006317001600000200000002006333005400530077001700165f3d2740, 0x530062320033005223007202007a006a001800000072006200520002000000, 0x53050000550035005418004534330000720062005223003d000d202700000000, 0x5300670054004728005c1f000000000000006463006200520032720002005400, 0x6333003272340045005325003539000000000073620063330072003200526400, 0x62005200327200000000000000000000005500735200057400426200645400, 0x6242000200530052321f005b6000000236002e270000000000730063330053, 0x32720073006300007200625728230000023d00000000000000047300637233, 0x327208003d3a003673390f002f28000000000052000000003300624200020052, 0x53007200620052320034000000000000000000005434433300530062005200, 0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_232_58 : (checkPacked V1_232 VJ_232 8 128 255 255 254 0x10000000100010001 0x10001000109080001060201000100 (.mk 0 0 [0x1300000000000000005300436200523256003600383c3a241f2712001c001b0c, 0x5200245400531e005c0017320015003e0e003d00363a0008, 0x62005200000000000000160006245255001454005300373a00383b13003f32, 0x3217050000000000000000004362005200630053330038450035747273000053, 0x67667900787200000000000000523500530055070006003734003e0038006774, 0x121a000000005200320000005200000000630062003400730053333732006e00, 0x78720000000000003500050054330038005717001600377432071542004b0000, 0x781d2723000b021b000000000054730063005300000000326200520067667900, 0x12241505290000523f0f030000000000330352003262004300550064005400, 0x48152629000000530072006200523200000000000000000054520053333234, 0x36001200000000000006007200755432005600530037340000003312003224, 0x530072005232000000000000000034320024520056540053003f1e2500353b, 0x2400535200430062006300651512002573001c29007700161700070000, 0x53005232003700000000005333005200363200353b081f1c03150000000000, 0x6200525400530075357434003300570037007605720073320000000000556462, 0x64340033720012540053007545007332003700760000000000000000000063, 0x4333006200523400363200350065457400537273000000000000000063620052, 0x54520073006200634300530003323300580077003808000000000000000000, 0x3200070074340035330058003800451800100046000000000000000074003464, 0x53556300640077000032700060001e792c0000000000000000646354006206, 0x272300000000000000003300343254005300353b1700373a0000000000005452, 0x2240006003e003d3a000000000000003202006345520053003524131f000d, 0x736200634333520013005300540038053200373a000000, 0x16003d3a330000000037007434003533007200680058003800450800200046, 0x530072005232003600740018004727001707])).1 = true := by decide +kernel
private theorem cert_232 : NodeRefuted V1_232 VJ_232 IR_232 IB_232 :=
  (branchNode_ok (R := IR_232) (B := IB_232) (R1 := 0x1010000000100010001) (B1 := 0x10001000101000001000000000000) ⟨4, by decide⟩ ⟨8, by decide⟩ (by decide +kernel) (by decide +kernel) (branchNode_ok (R := 0x1010000000100010001) (B := 0x10001000100000001000000000000) (R1 := 0x1010000010100010001) (B1 := 0x10001000100000001010000000000) ⟨2, by decide⟩ ⟨8, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_232_0) (branchNode_ok (R := 0x1010000000100010001) (B := 0x10001000100000001010000000000) (R1 := 0x1010000080100010001) (B1 := 0x10001000100000001090000000000) ⟨2, by decide⟩ ⟨11, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_232_1) (branchNode_ok (R := 0x1010000000100010001) (B := 0x10001000100000001090000000000) (R1 := 0x9010000000100010001) (B1 := 0x10001000108000001090000000000) ⟨4, by decide⟩ ⟨11, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_232_2) (branchNode_ok (R := 0x1010000000100010001) (B := 0x10001000108000001090000000000) (R1 := 0x1010000000100010801) (B1 := 0x10001000108000001090000000800) ⟨0, by decide⟩ ⟨11, by decide⟩ (by decide +kernel) (by decide +kernel) (branchNode_ok (R := 0x1010000000100010801) (B := 0x10001000108000001090000000000) (R1 := 0x1010000000108010801) (B1 := 0x10001000108000001090008000000) ⟨1, by decide⟩ ⟨11, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_232_3) (branchNode_ok (R := 0x1010000000100010801) (B := 0x10001000108000001090008000000) (R1 := 0x1010000000100090801) (B1 := 0x10001000108000001090008080000) ⟨1, by decide⟩ ⟨3, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_232_4) (branchNode_ok (R := 0x1010000000100010801) (B := 0x10001000108000001090008080000) (R1 := 0x1010000000100050801) (B1 := 0x100010001080000010900080c0000) ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_232_5) (leafNode_ok raw_232_6)))) (branchNode_ok (R := 0x1010000000100010001) (B := 0x10001000108000001090000000800) (R1 := 0x1010000000100010009) (B1 := 0x10001000108000001090000000808) ⟨0, by decide⟩ ⟨3, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_232_7) (branchNode_ok (R := 0x1010000000100010001) (B := 0x10001000108000001090000000808) (R1 := 0x1010000000100010005) (B1 := 0x1000100010800000109000000080c) ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_232_8) (leafNode_ok raw_232_9))))))) (branchNode_ok (R := 0x10000000100010001) (B := 0x10001000101000001000000000000) (R1 := 0x8010000000100010001) (B1 := 0x10001000109000001000000000000) ⟨4, by decide⟩ ⟨11, by decide⟩ (by decide +kernel) (by decide +kernel) (branchNode_ok (R := 0x8010000000100010001) (B := 0x10001000101000001000000000000) (R1 := 0x8010000010100010001) (B1 := 0x10001000101000001010000000000) ⟨2, by decide⟩ ⟨8, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_232_10) (branchNode_ok (R := 0x8010000000100010001) (B := 0x10001000101000001010000000000) (R1 := 0x8010000040100010001) (B1 := 0x10001000101000001050000000000) ⟨2, by decide⟩ ⟨10, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_232_11) (branchNode_ok (R := 0x8010000000100010001) (B := 0x10001000101000001050000000000) (R1 := 0xc010000000100010001) (B1 := 0x10001000105000001050000000000) ⟨4, by decide⟩ ⟨10, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_232_12) (branchNode_ok (R := 0x8010000000100010001) (B := 0x10001000105000001050000000000) (R1 := 0x8010000080100010001) (B1 := 0x100010001050000010d0000000000) ⟨2, by decide⟩ ⟨11, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_232_13) (branchNode_ok (R := 0x8010000000100010001) (B := 0x100010001050000010d0000000000) (R1 := 0x8010000000100010101) (B1 := 0x100010001050000010d0000000100) ⟨0, by decide⟩ ⟨8, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_232_14) (leafNode_ok raw_232_15)))))) (branchNode_ok (R := 0x10000000100010001) (B := 0x10001000109000001000000000000) (R1 := 0x10000020100010001) (B1 := 0x10001000109000001020000000000) ⟨2, by decide⟩ ⟨9, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_232_16) (branchNode_ok (R := 0x10000000100010001) (B := 0x10001000109000001020000000000) (R1 := 0x90000000100010001) (B1 := 0x10001000109080001020000000000) ⟨4, by decide⟩ ⟨3, by decide⟩ (by decide +kernel) (by decide +kernel) (branchNode_ok (R := 0x90000000100010001) (B := 0x10001000109000001020000000000) (R1 := 0x90000010100010001) (B1 := 0x10001000109000001030000000000) ⟨2, by decide⟩ ⟨8, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_232_17) (branchNode_ok (R := 0x90000000100010001) (B := 0x10001000109000001030000000000) (R1 := 0x90000000100010003) (B1 := 0x10001000109000001030000000002) ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide +kernel) (by decide +kernel) (branchNode_ok (R := 0x90000000100010003) (B := 0x10001000109000001030000000000) (R1 := 0x90000000100030003) (B1 := 0x10001000109000001030000020000) ⟨1, by decide⟩ ⟨1, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_232_18) (branchNode_ok (R := 0x90000000100010003) (B := 0x10001000109000001030000020000) (R1 := 0x90000000300010003) (B1 := 0x10001000109000001030200020000) ⟨2, by decide⟩ ⟨1, by decide⟩ (by decide +kernel) (by decide +kernel) (branchNode_ok (R := 0x90000000300010003) (B := 0x10001000109000001030000020000) (R1 := 0x90000000302010003) (B1 := 0x10001000109000001030002020000) ⟨1, by decide⟩ ⟨9, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_232_19) (branchNode_ok (R := 0x90000000300010003) (B := 0x10001000109000001030002020000) (R1 := 0x90000000301010003) (B1 := 0x10001000109000001030003020000) ⟨1, by decide⟩ ⟨8, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_232_20) (leafNode_ok raw_232_21))) (leafNode_ok raw_232_22))) (branchNode_ok (R := 0x90000000100010001) (B := 0x10001000109000001030000000002) (R1 := 0xd0000000100010001) (B1 := 0x10001000109040001030000000002) ⟨4, by decide⟩ ⟨2, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_232_23) (branchNode_ok (R := 0x90000000100010001) (B := 0x10001000109040001030000000002) (R1 := 0x90000000108010001) (B1 := 0x10001000109040001030008000002) ⟨1, by decide⟩ ⟨11, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_232_24) (branchNode_ok (R := 0x90000000100010001) (B := 0x10001000109040001030008000002) (R1 := 0x90000000100010201) (B1 := 0x10001000109040001030008000202) ⟨0, by decide⟩ ⟨9, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_232_25) (branchNode_ok (R := 0x90000000100010001) (B := 0x10001000109040001030008000202) (R1 := 0x90000080100010001) (B1 := 0x100010001090400010b0008000202) ⟨2, by decide⟩ ⟨11, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_232_26) (branchNode_ok (R := 0x90000000100010001) (B := 0x100010001090400010b0008000202) (R1 := 0x90000040100010001) (B1 := 0x100010001090400010f0008000202) ⟨2, by decide⟩ ⟨10, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_232_27) (branchNode_ok (R := 0x90000000100010001) (B := 0x100010001090400010f0008000202) (R1 := 0x90000000101010001) (B1 := 0x100010001090400010f0009000202) ⟨1, by decide⟩ ⟨8, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_232_28) (branchNode_ok (R := 0x90000000100010001) (B := 0x100010001090400010f0009000202) (R1 := 0x90000000100010101) (B1 := 0x100010001090400010f0009000302) ⟨0, by decide⟩ ⟨8, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_232_29) (leafNode_ok raw_232_30)))))))))) (branchNode_ok (R := 0x10000000100010001) (B := 0x10001000109080001020000000000) (R1 := 0x10000040100010001) (B1 := 0x10001000109080001060000000000) ⟨2, by decide⟩ ⟨10, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_232_31) (branchNode_ok (R := 0x10000000100010001) (B := 0x10001000109080001060000000000) (R1 := 0x10000000100010101) (B1 := 0x10001000109080001060000000100) ⟨0, by decide⟩ ⟨8, by decide⟩ (by decide +kernel) (by decide +kernel) (branchNode_ok (R := 0x10000000100010101) (B := 0x10001000109080001060000000000) (R1 := 0x10000000100090101) (B1 := 0x10001000109080001060000080000) ⟨1, by decide⟩ ⟨3, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_232_32) (branchNode_ok (R := 0x10000000100010101) (B := 0x10001000109080001060000080000) (R1 := 0x10000000101010101) (B1 := 0x10001000109080001060001080000) ⟨1, by decide⟩ ⟨8, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_232_33) (branchNode_ok (R := 0x10000000100010101) (B := 0x10001000109080001060001080000) (R1 := 0x10000000104010101) (B1 := 0x10001000109080001060005080000) ⟨1, by decide⟩ ⟨10, by decide⟩ (by decide +kernel) (by decide +kernel) (branchNode_ok (R := 0x10000000104010101) (B := 0x10001000109080001060001080000) (R1 := 0x1000000010c010101) (B1 := 0x10001000109080001060009080000) ⟨1, by decide⟩ ⟨11, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_232_34) (branchNode_ok (R := 0x10000000104010101) (B := 0x10001000109080001060009080000) (R1 := 0x10000800104010101) (B1 := 0x10001000109080001860009080000) ⟨2, by decide⟩ ⟨15, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_232_35) (branchNode_ok (R := 0x10000000104010101) (B := 0x10001000109080001860009080000) (R1 := 0x10800000104010101) (B1 := 0x10001000109080801860009080000) ⟨3, by decide⟩ ⟨11, by decide⟩ (by decide +kernel) (by decide +kernel) (branchNode_ok (R := 0x10800000104010101) (B := 0x10001000109080001860009080000) (R1 := 0x10880000104010101) (B1 := 0x10001000109080081860009080000) ⟨3, by decide⟩ ⟨7, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_232_36) (branchNode_ok (R := 0x10800000104010101) (B := 0x10001000109080081860009080000) (R1 := 0x10800000104012101) (B1 := 0x10001000109080081860009082000) ⟨0, by decide⟩ ⟨13, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_232_37) (leafNode_ok raw_232_38))) (leafNode_ok raw_232_39)))) (branchNode_ok (R := 0x10000000100010101) (B := 0x10001000109080001060005080000) (R1 := 0x10000800100010101) (B1 := 0x10001000109080001860005080000) ⟨2, by decide⟩ ⟨15, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_232_40) (branchNode_ok (R := 0x10000000100010101) (B := 0x10001000109080001860005080000) (R1 := 0x10000000100210101) (B1 := 0x10001000109080001860005280000) ⟨1, by decide⟩ ⟨5, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_232_41) (leafNode_ok raw_232_42)))))) (branchNode_ok (R := 0x10000000100010001) (B := 0x10001000109080001060000000100) (R1 := 0x10000000101010001) (B1 := 0x10001000109080001060001000100) ⟨1, by decide⟩ ⟨8, by decide⟩ (by decide +kernel) (by decide +kernel) (branchNode_ok (R := 0x10000000101010001) (B := 0x10001000109080001060000000100) (R1 := 0x10000000101010009) (B1 := 0x10001000109080001060000000108) ⟨0, by decide⟩ ⟨3, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_232_43) (branchNode_ok (R := 0x10000000101010001) (B := 0x10001000109080001060000000108) (R1 := 0x10000000101010401) (B1 := 0x10001000109080001060000000508) ⟨0, by decide⟩ ⟨10, by decide⟩ (by decide +kernel) (by decide +kernel) (branchNode_ok (R := 0x10000000101010401) (B := 0x10001000109080001060000000108) (R1 := 0x10000000101010c01) (B1 := 0x10001000109080001060000000908) ⟨0, by decide⟩ ⟨11, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_232_44) (branchNode_ok (R := 0x10000000101010401) (B := 0x10001000109080001060000000908) (R1 := 0x10000800101010401) (B1 := 0x10001000109080001860000000908) ⟨2, by decide⟩ ⟨15, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_232_45) (branchNode_ok (R := 0x10000000101010401) (B := 0x10001000109080001860000000908) (R1 := 0x10800000101010401) (B1 := 0x10001000109080801860000000908) ⟨3, by decide⟩ ⟨11, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_232_46) (leafNode_ok raw_232_47)))) (leafNode_ok raw_232_48))) (branchNode_ok (R := 0x10000000100010001) (B := 0x10001000109080001060001000100) (R1 := 0x10000000300010001) (B1 := 0x10001000109080001060201000100) ⟨2, by decide⟩ ⟨1, by decide⟩ (by decide +kernel) (by decide +kernel) (branchNode_ok (R := 0x10000000300010001) (B := 0x10001000109080001060001000100) (R1 := 0x10000000300010801) (B1 := 0x10001000109080001060001000900) ⟨0, by decide⟩ ⟨11, by decide⟩ (by decide +kernel) (by decide +kernel) (branchNode_ok (R := 0x10000000300010801) (B := 0x10001000109080001060001000100) (R1 := 0x10000000308010801) (B1 := 0x10001000109080001060009000100) ⟨1, by decide⟩ ⟨11, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_232_49) (branchNode_ok (R := 0x10000000300010801) (B := 0x10001000109080001060009000100) (R1 := 0x10000000304010801) (B1 := 0x1000100010908000106000d000100) ⟨1, by decide⟩ ⟨10, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_232_50) (branchNode_ok (R := 0x10000000300010801) (B := 0x1000100010908000106000d000100) (R1 := 0x10000000302010801) (B1 := 0x1000100010908000106000f000100) ⟨1, by decide⟩ ⟨9, by decide⟩ (by decide +kernel) (by decide +kernel) (branchNode_ok (R := 0x10000000302010801) (B := 0x1000100010908000106000d000100) (R1 := 0x10000000302210801) (B1 := 0x1000100010908000106000d200100) ⟨1, by decide⟩ ⟨5, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_232_51) (leafNode_ok raw_232_52)) (leafNode_ok raw_232_53)))) (branchNode_ok (R := 0x10000000300010001) (B := 0x10001000109080001060001000900) (R1 := 0x10000000300010401) (B1 := 0x10001000109080001060001000d00) ⟨0, by decide⟩ ⟨10, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_232_54) (branchNode_ok (R := 0x10000000300010001) (B := 0x10001000109080001060001000d00) (R1 := 0x10000000300010201) (B1 := 0x10001000109080001060001000f00) ⟨0, by decide⟩ ⟨9, by decide⟩ (by decide +kernel) (by decide +kernel) (branchNode_ok (R := 0x10000000300010201) (B := 0x10001000109080001060001000d00) (R1 := 0x10000000300010221) (B1 := 0x10001000109080001060001000d20) ⟨0, by decide⟩ ⟨5, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_232_55) (leafNode_ok raw_232_56)) (leafNode_ok raw_232_57)))) (leafNode_ok raw_232_58)))))))))

private def V1_240 : Nat := 0x155573777777f00007f7f37517fff0000775100007fff000000000000f751
private def VJ_240 : Nat := 0x155573777777f0f7f7f7f3f7f7fff01ff7fff3fff7fff1fff7fff7fffffff
private def IR_240 : Nat := 0x1000100010001
private def IB_240 : Nat := 0x10001000100010000000000000000
private theorem meta_240 : checkColMeta 240 V1_240 VJ_240 IR_240 IB_240 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_240_0 : (checkPacked V1_240 VJ_240 8 128 255 255 254 IR_240 IB_240 (.mk 0 0 [0x426500540063005343174400452d13002c000c003a0033001c00290019090032, 0x7b16001f0068000e000000000000000000000027000700553574736200035200, 0x6335002543624265005500547300527406000e0000000000005222004215001e, 0x362640054520063430042005600532774000000000000000000007544004500, 0x6300530062005272730d262228003727241b002a001a3a0000000000000000, 0x75251e0030002f23003b000300000000000000730072006200560000000054, 0x54000f2800080077001600000000000073004252330072006200560063005327, 0xd006200481612180037172b2c14002202000000000052006400633300532500, 0x152e0020001f0000000000000054006300530072005242000000540053005242, 0x54006200561800080047002616000000003300620042005600630053170045, 0x630055006200520076082824002a003727002f221c00000000000000004233, 0x800481814001a003717001f122c000000000000007300720062005626000073, 0x44004363005300521600650064006242000000540063005300720062005242, 0x420056006317442d1300290003000200000219000000000000000000540072, 0x520042054400722243001f00650058003e004d00480000000000003362520053, 0x440062520042250500720016006500067336003e0000000000005400, 0x7006505444300336252004255006473007200630053277400750000, 0x0])).1 = true := by decide +kernel
private theorem cert_240 : NodeRefuted V1_240 VJ_240 IR_240 IB_240 :=
  (leafNode_ok raw_240_0)

end R45H2Direct

theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H2_R1_H4_R1_H3_R2.H2 := by
  intro r hmax hcol
  have hmax' : ∀ p q, R45H2Direct.IsAuto 8 R45H2Direct.g8Mask p → R45H2Direct.IsAuto 16 R45H2Direct.g16Mask q →
      R45H2Direct.lexCol R45H2Direct.allCols (R45H2Direct.extRows (fun i j => r (p i) (q j))) ≤
      R45H2Direct.lexCol R45H2Direct.allCols (R45H2Direct.extRows r) := by
    intro p q hp hq
    have hm := hmax p q hp hq
    change OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H2_R1_H4_R1_H3_R2.H2.lex _ _ ≤
           OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H2_R1_H4_R1_H3_R2.H2.lex _ _ at hm
    rwa [R45H2Direct.h2_lex_eq, R45H2Direct.h2_lex_eq] at hm
  have hcol' : R45H2Direct.colWord (fun i => r i 0) ∈ [170, 204, 210, 212, 216, 228, 232, 240] := by
    rwa [R45H2Direct.h2_lex_eq] at hcol
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hcol'
  rcases hcol' with h | h | h | h | h | h | h | h
  · exact R45H2Direct.refute_col R45H2Direct.meta_170 R45H2Direct.cert_170 r hmax' h
  · exact R45H2Direct.refute_col R45H2Direct.meta_204 R45H2Direct.cert_204 r hmax' h
  · exact R45H2Direct.refute_col R45H2Direct.meta_210 R45H2Direct.cert_210 r hmax' h
  · exact R45H2Direct.refute_col R45H2Direct.meta_212 R45H2Direct.cert_212 r hmax' h
  · exact R45H2Direct.refute_col R45H2Direct.meta_216 R45H2Direct.cert_216 r hmax' h
  · exact R45H2Direct.refute_col R45H2Direct.meta_228 R45H2Direct.cert_228 r hmax' h
  · exact R45H2Direct.refute_col R45H2Direct.meta_232 R45H2Direct.cert_232 r hmax' h
  · exact R45H2Direct.refute_col R45H2Direct.meta_240 R45H2Direct.cert_240 r hmax' h
