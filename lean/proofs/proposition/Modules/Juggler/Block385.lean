import Juggler.Descent

namespace Juggler.Block385

private theorem checked1 : oddBlock 11 3153921 = true := by decide +kernel
private theorem checked2 : oddBlock 11 3155969 = true := by decide +kernel
private theorem checked3 : oddBlock 11 3158017 = true := by decide +kernel
private theorem checked4 : oddBlock 11 3160065 = true := by decide +kernel

theorem covered (i : Nat) (lo : 3153921 ≤ i) (hi : i < 3162113) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 3158017
  ·
    by_cases cut1_2 : i < 3155969
    ·
      exact oddBlockSound 11 3153921 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3155969 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 3160065
    ·
      exact oddBlockSound 11 3158017 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3160065 checked4 i (by omega) (by omega)

end Juggler.Block385
