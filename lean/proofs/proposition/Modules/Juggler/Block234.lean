import Juggler.Descent

namespace Juggler.Block234

private theorem checked1 : oddBlock 11 1916929 = true := by decide +kernel
private theorem checked2 : oddBlock 11 1918977 = true := by decide +kernel
private theorem checked3 : oddBlock 11 1921025 = true := by decide +kernel
private theorem checked4 : oddBlock 11 1923073 = true := by decide +kernel

theorem covered (i : Nat) (lo : 1916929 ≤ i) (hi : i < 1925121) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 1921025
  ·
    by_cases cut1_2 : i < 1918977
    ·
      exact oddBlockSound 11 1916929 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1918977 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 1923073
    ·
      exact oddBlockSound 11 1921025 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1923073 checked4 i (by omega) (by omega)

end Juggler.Block234
