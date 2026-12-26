import Juggler.Descent

namespace Juggler.Block373

private theorem checked1 : oddBlock 11 3055617 = true := by decide +kernel
private theorem checked2 : oddBlock 11 3057665 = true := by decide +kernel
private theorem checked3 : oddBlock 11 3059713 = true := by decide +kernel
private theorem checked4 : oddBlock 11 3061761 = true := by decide +kernel

theorem covered (i : Nat) (lo : 3055617 ≤ i) (hi : i < 3063809) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 3059713
  ·
    by_cases cut1_2 : i < 3057665
    ·
      exact oddBlockSound 11 3055617 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3057665 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 3061761
    ·
      exact oddBlockSound 11 3059713 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3061761 checked4 i (by omega) (by omega)

end Juggler.Block373
