import Juggler.Descent

namespace Juggler.Block141

private theorem checked1 : oddBlock 11 1155073 = true := by decide +kernel
private theorem checked2 : oddBlock 11 1157121 = true := by decide +kernel
private theorem checked3 : oddBlock 11 1159169 = true := by decide +kernel
private theorem checked4 : oddBlock 11 1161217 = true := by decide +kernel

theorem covered (i : Nat) (lo : 1155073 ≤ i) (hi : i < 1163265) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 1159169
  ·
    by_cases cut1_2 : i < 1157121
    ·
      exact oddBlockSound 11 1155073 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1157121 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 1161217
    ·
      exact oddBlockSound 11 1159169 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1161217 checked4 i (by omega) (by omega)

end Juggler.Block141
