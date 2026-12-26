import Juggler.Descent

namespace Juggler.Block301

private theorem checked1 : oddBlock 11 2465793 = true := by decide +kernel
private theorem checked2 : oddBlock 11 2467841 = true := by decide +kernel
private theorem checked3 : oddBlock 11 2469889 = true := by decide +kernel
private theorem checked4 : oddBlock 11 2471937 = true := by decide +kernel

theorem covered (i : Nat) (lo : 2465793 ≤ i) (hi : i < 2473985) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 2469889
  ·
    by_cases cut1_2 : i < 2467841
    ·
      exact oddBlockSound 11 2465793 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2467841 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 2471937
    ·
      exact oddBlockSound 11 2469889 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2471937 checked4 i (by omega) (by omega)

end Juggler.Block301
