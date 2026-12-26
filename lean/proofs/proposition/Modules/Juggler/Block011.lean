import Juggler.Descent

namespace Juggler.Block011

private theorem checked1 : oddBlock 11 90113 = true := by decide +kernel
private theorem checked2 : oddBlock 11 92161 = true := by decide +kernel
private theorem checked3 : oddBlock 11 94209 = true := by decide +kernel
private theorem checked4 : oddBlock 11 96257 = true := by decide +kernel

theorem covered (i : Nat) (lo : 90113 ≤ i) (hi : i < 98305) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 94209
  ·
    by_cases cut1_2 : i < 92161
    ·
      exact oddBlockSound 11 90113 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 92161 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 96257
    ·
      exact oddBlockSound 11 94209 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 96257 checked4 i (by omega) (by omega)

end Juggler.Block011
