import Juggler.Descent

namespace Juggler.Block464

private theorem checked1 : oddBlock 11 3801089 = true := by decide +kernel
private theorem checked2 : oddBlock 11 3803137 = true := by decide +kernel
private theorem checked3 : oddBlock 11 3805185 = true := by decide +kernel
private theorem checked4 : oddBlock 11 3807233 = true := by decide +kernel

theorem covered (i : Nat) (lo : 3801089 ≤ i) (hi : i < 3809281) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 3805185
  ·
    by_cases cut1_2 : i < 3803137
    ·
      exact oddBlockSound 11 3801089 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3803137 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 3807233
    ·
      exact oddBlockSound 11 3805185 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3807233 checked4 i (by omega) (by omega)

end Juggler.Block464
