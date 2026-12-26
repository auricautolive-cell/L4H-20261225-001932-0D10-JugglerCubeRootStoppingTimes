import Juggler.Descent

namespace Juggler.Block136

private theorem checked1 : oddBlock 11 1114113 = true := by decide +kernel
private theorem checked2 : oddBlock 11 1116161 = true := by decide +kernel
private theorem checked3 : oddBlock 11 1118209 = true := by decide +kernel
private theorem checked4 : oddBlock 11 1120257 = true := by decide +kernel

theorem covered (i : Nat) (lo : 1114113 ≤ i) (hi : i < 1122305) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 1118209
  ·
    by_cases cut1_2 : i < 1116161
    ·
      exact oddBlockSound 11 1114113 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1116161 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 1120257
    ·
      exact oddBlockSound 11 1118209 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1120257 checked4 i (by omega) (by omega)

end Juggler.Block136
