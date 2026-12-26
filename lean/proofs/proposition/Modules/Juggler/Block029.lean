import Juggler.Descent

namespace Juggler.Block029

private theorem checked1 : oddBlock 11 237569 = true := by decide +kernel
private theorem checked2 : oddBlock 11 239617 = true := by decide +kernel
private theorem checked3 : oddBlock 11 241665 = true := by decide +kernel
private theorem checked4 : oddBlock 11 243713 = true := by decide +kernel

theorem covered (i : Nat) (lo : 237569 ≤ i) (hi : i < 245761) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 241665
  ·
    by_cases cut1_2 : i < 239617
    ·
      exact oddBlockSound 11 237569 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 239617 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 243713
    ·
      exact oddBlockSound 11 241665 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 243713 checked4 i (by omega) (by omega)

end Juggler.Block029
