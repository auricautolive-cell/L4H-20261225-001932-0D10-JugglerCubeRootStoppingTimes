import Juggler.Descent

namespace Juggler.Block264

private theorem checked1 : oddBlock 11 2162689 = true := by decide +kernel
private theorem checked2 : oddBlock 11 2164737 = true := by decide +kernel
private theorem checked3 : oddBlock 11 2166785 = true := by decide +kernel
private theorem checked4 : oddBlock 11 2168833 = true := by decide +kernel

theorem covered (i : Nat) (lo : 2162689 ≤ i) (hi : i < 2170881) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 2166785
  ·
    by_cases cut1_2 : i < 2164737
    ·
      exact oddBlockSound 11 2162689 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2164737 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 2168833
    ·
      exact oddBlockSound 11 2166785 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2168833 checked4 i (by omega) (by omega)

end Juggler.Block264
