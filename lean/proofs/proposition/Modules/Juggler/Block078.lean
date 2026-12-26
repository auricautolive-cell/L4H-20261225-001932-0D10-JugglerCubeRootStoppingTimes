import Juggler.Descent

namespace Juggler.Block078

private theorem checked1 : oddBlock 11 638977 = true := by decide +kernel
private theorem checked2 : oddBlock 11 641025 = true := by decide +kernel
private theorem checked3 : oddBlock 11 643073 = true := by decide +kernel
private theorem checked4 : oddBlock 11 645121 = true := by decide +kernel

theorem covered (i : Nat) (lo : 638977 ≤ i) (hi : i < 647169) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 643073
  ·
    by_cases cut1_2 : i < 641025
    ·
      exact oddBlockSound 11 638977 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 641025 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 645121
    ·
      exact oddBlockSound 11 643073 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 645121 checked4 i (by omega) (by omega)

end Juggler.Block078
