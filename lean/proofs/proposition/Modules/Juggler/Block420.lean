import Juggler.Descent

namespace Juggler.Block420

private theorem checked1 : oddBlock 11 3440641 = true := by decide +kernel
private theorem checked2 : oddBlock 11 3442689 = true := by decide +kernel
private theorem checked3 : oddBlock 11 3444737 = true := by decide +kernel
private theorem checked4 : oddBlock 11 3446785 = true := by decide +kernel

theorem covered (i : Nat) (lo : 3440641 ≤ i) (hi : i < 3448833) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 3444737
  ·
    by_cases cut1_2 : i < 3442689
    ·
      exact oddBlockSound 11 3440641 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3442689 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 3446785
    ·
      exact oddBlockSound 11 3444737 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3446785 checked4 i (by omega) (by omega)

end Juggler.Block420
