import Juggler.Descent

namespace Juggler.Block339

private theorem checked1 : oddBlock 11 2777089 = true := by decide +kernel
private theorem checked2 : oddBlock 11 2779137 = true := by decide +kernel
private theorem checked3 : oddBlock 11 2781185 = true := by decide +kernel
private theorem checked4 : oddBlock 11 2783233 = true := by decide +kernel

theorem covered (i : Nat) (lo : 2777089 ≤ i) (hi : i < 2785281) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 2781185
  ·
    by_cases cut1_2 : i < 2779137
    ·
      exact oddBlockSound 11 2777089 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2779137 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 2783233
    ·
      exact oddBlockSound 11 2781185 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2783233 checked4 i (by omega) (by omega)

end Juggler.Block339
