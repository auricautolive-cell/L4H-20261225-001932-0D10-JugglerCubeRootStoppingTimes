import Juggler.Descent

namespace Juggler.Block342

private theorem checked1 : oddBlock 11 2801665 = true := by decide +kernel
private theorem checked2 : oddBlock 11 2803713 = true := by decide +kernel
private theorem checked3 : oddBlock 11 2805761 = true := by decide +kernel
private theorem checked4 : oddBlock 11 2807809 = true := by decide +kernel

theorem covered (i : Nat) (lo : 2801665 ≤ i) (hi : i < 2809857) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 2805761
  ·
    by_cases cut1_2 : i < 2803713
    ·
      exact oddBlockSound 11 2801665 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2803713 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 2807809
    ·
      exact oddBlockSound 11 2805761 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2807809 checked4 i (by omega) (by omega)

end Juggler.Block342
