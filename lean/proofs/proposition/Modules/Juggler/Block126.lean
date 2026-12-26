import Juggler.Descent

namespace Juggler.Block126

private theorem checked1 : oddBlock 11 1032193 = true := by decide +kernel
private theorem checked2 : oddBlock 11 1034241 = true := by decide +kernel
private theorem checked3 : oddBlock 11 1036289 = true := by decide +kernel
private theorem checked4 : oddBlock 11 1038337 = true := by decide +kernel

theorem covered (i : Nat) (lo : 1032193 ≤ i) (hi : i < 1040385) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 1036289
  ·
    by_cases cut1_2 : i < 1034241
    ·
      exact oddBlockSound 11 1032193 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1034241 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 1038337
    ·
      exact oddBlockSound 11 1036289 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1038337 checked4 i (by omega) (by omega)

end Juggler.Block126
