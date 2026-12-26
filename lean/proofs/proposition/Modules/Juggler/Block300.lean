import Juggler.Descent

namespace Juggler.Block300

private theorem checked1 : oddBlock 11 2457601 = true := by decide +kernel
private theorem checked2 : oddBlock 11 2459649 = true := by decide +kernel
private theorem checked3 : oddBlock 11 2461697 = true := by decide +kernel
private theorem checked4 : oddBlock 11 2463745 = true := by decide +kernel

theorem covered (i : Nat) (lo : 2457601 ≤ i) (hi : i < 2465793) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 2461697
  ·
    by_cases cut1_2 : i < 2459649
    ·
      exact oddBlockSound 11 2457601 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2459649 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 2463745
    ·
      exact oddBlockSound 11 2461697 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2463745 checked4 i (by omega) (by omega)

end Juggler.Block300
