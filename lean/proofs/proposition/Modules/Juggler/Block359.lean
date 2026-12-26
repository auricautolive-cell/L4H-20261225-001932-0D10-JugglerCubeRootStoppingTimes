import Juggler.Descent

namespace Juggler.Block359

private theorem checked1 : oddBlock 11 2940929 = true := by decide +kernel
private theorem checked2 : oddBlock 11 2942977 = true := by decide +kernel
private theorem checked3 : oddBlock 11 2945025 = true := by decide +kernel
private theorem checked4 : oddBlock 11 2947073 = true := by decide +kernel

theorem covered (i : Nat) (lo : 2940929 ≤ i) (hi : i < 2949121) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 2945025
  ·
    by_cases cut1_2 : i < 2942977
    ·
      exact oddBlockSound 11 2940929 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2942977 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 2947073
    ·
      exact oddBlockSound 11 2945025 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2947073 checked4 i (by omega) (by omega)

end Juggler.Block359
