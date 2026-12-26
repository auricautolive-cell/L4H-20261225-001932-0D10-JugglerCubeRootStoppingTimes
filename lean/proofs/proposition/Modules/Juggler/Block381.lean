import Juggler.Descent

namespace Juggler.Block381

private theorem checked1 : oddBlock 11 3121153 = true := by decide +kernel
private theorem checked2 : oddBlock 11 3123201 = true := by decide +kernel
private theorem checked3 : oddBlock 11 3125249 = true := by decide +kernel
private theorem checked4 : oddBlock 11 3127297 = true := by decide +kernel

theorem covered (i : Nat) (lo : 3121153 ≤ i) (hi : i < 3129345) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 3125249
  ·
    by_cases cut1_2 : i < 3123201
    ·
      exact oddBlockSound 11 3121153 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3123201 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 3127297
    ·
      exact oddBlockSound 11 3125249 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3127297 checked4 i (by omega) (by omega)

end Juggler.Block381
