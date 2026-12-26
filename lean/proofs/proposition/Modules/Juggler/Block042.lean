import Juggler.Descent

namespace Juggler.Block042

private theorem checked1 : oddBlock 11 344065 = true := by decide +kernel
private theorem checked2 : oddBlock 11 346113 = true := by decide +kernel
private theorem checked3 : oddBlock 11 348161 = true := by decide +kernel
private theorem checked4 : oddBlock 11 350209 = true := by decide +kernel

theorem covered (i : Nat) (lo : 344065 ≤ i) (hi : i < 352257) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 348161
  ·
    by_cases cut1_2 : i < 346113
    ·
      exact oddBlockSound 11 344065 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 346113 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 350209
    ·
      exact oddBlockSound 11 348161 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 350209 checked4 i (by omega) (by omega)

end Juggler.Block042
