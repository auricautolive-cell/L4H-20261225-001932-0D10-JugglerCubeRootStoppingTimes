import Juggler.Descent

namespace Juggler.Block475

private theorem checked1 : oddBlock 11 3891201 = true := by decide +kernel
private theorem checked2 : oddBlock 11 3893249 = true := by decide +kernel
private theorem checked3 : oddBlock 11 3895297 = true := by decide +kernel
private theorem checked4 : oddBlock 11 3897345 = true := by decide +kernel

theorem covered (i : Nat) (lo : 3891201 ≤ i) (hi : i < 3899393) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 3895297
  ·
    by_cases cut1_2 : i < 3893249
    ·
      exact oddBlockSound 11 3891201 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3893249 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 3897345
    ·
      exact oddBlockSound 11 3895297 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3897345 checked4 i (by omega) (by omega)

end Juggler.Block475
