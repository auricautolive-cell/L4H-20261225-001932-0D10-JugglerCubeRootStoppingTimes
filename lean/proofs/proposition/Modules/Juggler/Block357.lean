import Juggler.Descent

namespace Juggler.Block357

private theorem checked1 : oddBlock 11 2924545 = true := by decide +kernel
private theorem checked2 : oddBlock 11 2926593 = true := by decide +kernel
private theorem checked3 : oddBlock 11 2928641 = true := by decide +kernel
private theorem checked4 : oddBlock 11 2930689 = true := by decide +kernel

theorem covered (i : Nat) (lo : 2924545 ≤ i) (hi : i < 2932737) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 2928641
  ·
    by_cases cut1_2 : i < 2926593
    ·
      exact oddBlockSound 11 2924545 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2926593 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 2930689
    ·
      exact oddBlockSound 11 2928641 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2930689 checked4 i (by omega) (by omega)

end Juggler.Block357
