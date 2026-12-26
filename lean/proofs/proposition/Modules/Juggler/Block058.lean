import Juggler.Descent

namespace Juggler.Block058

private theorem checked1 : oddBlock 11 475137 = true := by decide +kernel
private theorem checked2 : oddBlock 11 477185 = true := by decide +kernel
private theorem checked3 : oddBlock 11 479233 = true := by decide +kernel
private theorem checked4 : oddBlock 11 481281 = true := by decide +kernel

theorem covered (i : Nat) (lo : 475137 ≤ i) (hi : i < 483329) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 479233
  ·
    by_cases cut1_2 : i < 477185
    ·
      exact oddBlockSound 11 475137 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 477185 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 481281
    ·
      exact oddBlockSound 11 479233 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 481281 checked4 i (by omega) (by omega)

end Juggler.Block058
