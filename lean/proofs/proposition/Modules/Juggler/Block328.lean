import Juggler.Descent

namespace Juggler.Block328

private theorem checked1 : oddBlock 11 2686977 = true := by decide +kernel
private theorem checked2 : oddBlock 11 2689025 = true := by decide +kernel
private theorem checked3 : oddBlock 11 2691073 = true := by decide +kernel
private theorem checked4 : oddBlock 11 2693121 = true := by decide +kernel

theorem covered (i : Nat) (lo : 2686977 ≤ i) (hi : i < 2695169) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 2691073
  ·
    by_cases cut1_2 : i < 2689025
    ·
      exact oddBlockSound 11 2686977 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2689025 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 2693121
    ·
      exact oddBlockSound 11 2691073 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2693121 checked4 i (by omega) (by omega)

end Juggler.Block328
