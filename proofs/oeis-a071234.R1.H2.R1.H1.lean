import OMAReductions.R_oeis_a071234_R1_H2_R1
import Mathlib

open OMA.S_oeis_a071234
/-! Each `n ≤ 500` is settled by an explicit witness; primality is checked by `norm_num`. -/

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_oeis_a071234_R1_H2_R1.H1 := by
  intro n h0 h1 hN
  interval_cases n
  · exact ⟨7, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨919, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨11, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨13, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · omega
  · exact ⟨17, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨19, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨21121, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨23, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · omega
  · exact ⟨27127, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨29, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨31, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨33533, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · omega
  · exact ⟨37, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨39139, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨41, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨43, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · omega
  · exact ⟨47, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨49549, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨51151, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨53, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · omega
  · exact ⟨57457, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨59, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨61, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨63463, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · omega
  · exact ⟨67, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨690269, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨71, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨73, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · omega
  · exact ⟨77377, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨79, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨81181, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨83, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · omega
  · exact ⟨87187, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨89, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨91291, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨93493, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · omega
  · exact ⟨97, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨990599, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨101, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨103, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · omega
  · exact ⟨107, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨109, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨1114111, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨113, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · omega
  · exact ⟨1171117, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨1191119, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨1212121, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨12301123, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · omega
  · exact ⟨127, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨1294129, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨131, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨1333133, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · omega
  · exact ⟨137, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨139, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨1411141, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨1434143, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · omega
  · exact ⟨1475147, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨149, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨151, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨1534153, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · omega
  · exact ⟨157, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨1591159, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨1611161, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨163, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · omega
  · exact ⟨167, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨1693169, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨1712171, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨173, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · omega
  · exact ⟨1771177, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨179, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨181, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨1832183, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · omega
  · exact ⟨1876187, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨1891189, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨191, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨193, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · omega
  · exact ⟨197, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨199, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨2011201, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨2033203, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · omega
  · exact ⟨2072207, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨2096209, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨211, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨2132213, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · omega
  · exact ⟨2179217, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨21904219, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨2214221, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨223, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · omega
  · exact ⟨227, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨229, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨2314231, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨233, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · omega
  · exact ⟨2375237, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨239, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨241, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨2435243, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · omega
  · exact ⟨2475247, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨2495249, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨251, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨25308253, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · omega
  · exact ⟨257, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨2592259, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨2617261, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨263, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · omega
  · exact ⟨2674267, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨269, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨271, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨2732273, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · omega
  · exact ⟨277, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨2795279, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨281, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨283, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · omega
  · exact ⟨2871287, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨2892289, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨2911291, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨293, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · omega
  · exact ⟨2974297, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨2991299, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨3015301, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨30301303, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · omega
  · exact ⟨307, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨3094309, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨311, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨313, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · omega
  · exact ⟨317, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨3193319, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨3217321, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨32323, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · omega
  · exact ⟨3272327, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨32903329, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨331, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨3331333, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · omega
  · exact ⟨337, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨33908339, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨3417341, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨3439343, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · omega
  · exact ⟨347, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨349, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨3512351, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨353, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · omega
  · exact ⟨3572357, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨359, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨3613361, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨3635363, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · omega
  · exact ⟨367, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨36904369, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨3711371, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨373, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · omega
  · exact ⟨3771377, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨379, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨3812381, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨383, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · omega
  · exact ⟨3872387, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨389, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨3913391, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨3931393, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · omega
  · exact ⟨397, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨3991399, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨401, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨4032403, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · omega
  · exact ⟨4077407, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨409, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨41108411, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨4133413, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · omega
  · exact ⟨4172417, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨419, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨421, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨4234423, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · omega
  · exact ⟨4273427, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨4297429, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨431, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨433, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · omega
  · exact ⟨4379437, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨439, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨4415441, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨443, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · omega
  · exact ⟨4475447, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨449, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨4512451, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨4532453, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · omega
  · exact ⟨457, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨4591459, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨461, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨463, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · omega
  · exact ⟨467, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨4692469, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨4711471, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨4733473, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · omega
  · exact ⟨4774477, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨479, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨4812481, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨4832483, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · omega
  · exact ⟨487, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨4891489, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨491, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨4932493, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · omega
  · exact ⟨4976497, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨499, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨5014501, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨503, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · omega
  · exact ⟨5077507, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨509, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨5112511, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨5132513, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · omega
  · exact ⟨5175517, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨5192519, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨521, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨523, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · omega
  · exact ⟨5277527, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨5295529, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨5318531, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨5333533, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · omega
  · exact ⟨5372537, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨5391539, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨541, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨5435543, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · omega
  · exact ⟨547, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨5494549, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨5513551, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨5533553, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · omega
  · exact ⟨557, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨5593559, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨56114561, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨563, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · omega
  · exact ⟨56704567, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨569, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨571, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨5731573, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · omega
  · exact ⟨577, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨5795579, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨5816581, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨5832583, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · omega
  · exact ⟨587, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨58902589, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨5914591, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨593, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · omega
  · exact ⟨5975597, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨599, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨601, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨6031603, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · omega
  · exact ⟨607, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨6092609, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨6119611, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨613, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · omega
  · exact ⟨617, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨619, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨6212621, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨6231623, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · omega
  · exact ⟨6272627, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨62903629, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨631, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨6337633, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · omega
  · exact ⟨6373637, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨6395639, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨641, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨643, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · omega
  · exact ⟨647, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨64905649, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨6518651, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨653, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · omega
  · exact ⟨6571657, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨659, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨661, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨6631663, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · omega
  · exact ⟨6675667, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨6692669, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨6711671, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨673, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · omega
  · exact ⟨677, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨6792679, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨6811681, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨683, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · omega
  · exact ⟨6874687, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨6897689, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨691, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨6932693, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · omega
  · exact ⟨6975697, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨69902699, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨701, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨7033703, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · omega
  · exact ⟨7073707, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨709, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨7112711, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨71304713, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · omega
  · exact ⟨7177717, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨719, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨7212721, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨7234723, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · omega
  · exact ⟨727, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨7292729, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨7314731, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨733, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · omega
  · exact ⟨73703737, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨739, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨7414741, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨743, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · omega
  · exact ⟨74747, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨7491749, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨751, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨7531753, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · omega
  · exact ⟨757, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨7592759, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨761, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨76303763, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · omega
  · exact ⟨7674767, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨769, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨7718771, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨773, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · omega
  · exact ⟨7772777, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨77904779, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨7813781, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨7831783, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · omega
  · exact ⟨787, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨7892789, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨79101791, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨79309793, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · omega
  · exact ⟨797, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨79902799, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨8012801, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨8039803, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · omega
  · exact ⟨8071807, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨809, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨811, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨8134813, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · omega
  · exact ⟨8179817, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨8191819, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨821, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨823, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · omega
  · exact ⟨827, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨829, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨8315831, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨83303833, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · omega
  · exact ⟨8374837, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨839, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨8413841, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨8432843, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · omega
  · exact ⟨8472847, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨8492849, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨85107851, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨853, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · omega
  · exact ⟨857, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨859, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨8612861, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨863, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · omega
  · exact ⟨8674867, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨8694869, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨87106871, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨8731873, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · omega
  · exact ⟨877, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨87905879, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨881, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨883, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · omega
  · exact ⟨887, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨8892889, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨8917891, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨8937893, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · omega
  · exact ⟨89704897, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨8994899, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨9016901, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨9031903, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · omega
  · exact ⟨907, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨9091909, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨911, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨9135913, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · omega
  · exact ⟨9173917, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨919, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨92108921, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨9233923, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · omega
  · exact ⟨9272927, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨929, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨93106931, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨9334933, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · omega
  · exact ⟨937, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨9397939, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨941, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨9436943, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · omega
  · exact ⟨947, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨94949, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨9517951, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨953, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · omega
  · exact ⟨9572957, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨95959, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨9612961, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨9632963, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · omega
  · exact ⟨967, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨96901969, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨971, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨9733973, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · omega
  · exact ⟨977, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨9795979, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨9811981, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨983, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · omega
  · exact ⟨98704987, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨9896989, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨991, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨9938993, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · omega
  · exact ⟨997, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨99901999, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
  · exact ⟨100111001, by norm_num, by unfold BeginsAndEndsWith msbDigits; decide +kernel⟩
