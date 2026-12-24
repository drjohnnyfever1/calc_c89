calc_c89
========

C89 translation of the C11 calculator in calc_c11. Same expressions,
same results.

Integers and rational arithmetic are exact. Decimal results keep every
integer digit and a chosen number of fractional digits. Exact mode is
the default. A non-integer fraction is printed as n/d = decimal
(10/3 = 3.333..., using --prec digits). ans still stores the exact
fraction.

The limb arithmetic uses base 10000 so products fit in unsigned long
on both 32-bit Windows and 64-bit Unix. There is no long long, no
stdint.h, and no C99 for (int ...).


BUILD
-----

No extra libraries.

Unix:

    gcc -std=c89 -pedantic -O2 -o calc_c89 calc_c89.c

Windows, MinGW:

    gcc -std=c89 -pedantic -O2 -o calc_c89.exe calc_c89.c

Windows, Visual C++ (a .c file is compiled as C):

    cl /O2 /Fe:calc_c89.exe calc_c89.c


USAGE
-----

No arguments starts the prompt. Otherwise the arguments are one
expression. Success exits 0. An error exits 1.

    ./calc_c89
    ./calc_c89 "1/2 + 1/3"
    ./calc_c89 --approx --prec 20 "sin(pi/2)"

    Switch        Environment      Interactive   Effect
    ------        -----------      -----------   ------
    --exact       (default)        exact         exact rationals
    --approx      CALC_APPROX=1    approx        decimal arithmetic
    --decimal     CALC_DECIMAL=1   decimal       print exact results
                                               as decimals
    --fraction    (default)        fraction      print n/d = decimal
    --deg         CALC_DEG=1       deg           trig in degrees
    --rad         (default)        rad           radians
    --prec N                       (none)        fractional digits
                                                 default 100, minimum 5

An environment value that is empty or starts with 0 is off. Flags
override the environment.

Interactive commands: exact, approx, decimal, fraction, deg, rad,
history (hist), help, quit (exit). ans is the previous result.
name = expr stores a name for the session (128 names, last 100 results).

decimal only changes printing. The value stays an exact fraction, so
after --decimal 10/3, ans*3 is still 10. fraction turns that printing
off. --approx switches the arithmetic itself to decimals.

Operators: + - * / % ^ !. ^ is power. ** is not. Remainder uses floor
division, so -5 % 3 is 1 in both modes.

Functions: sqrt cbrt abs floor ceil round exp ln log log10 log2
sin cos tan asin acos atan atan2 sinh cosh tanh asinh acosh atanh
fact nCr nPr hypot.

Constants: pi e phi tau ln2 ln10 sqrt2. pi, e, ln2, and ln10 are
500 digits.

A missing operand, a second decimal point, or a missing ) is an error.


LIMITS
------

- Factorials, integer exponents, and the second argument of nCr / nPr
  stop at 1,000,000.
- Trig arguments stop at 4000 integer digits.
- exp refuses a result of more than about 5000 digits.
- Scientific-notation exponents stop at 1,000,000.


CHANGELOG
---------

2026-12-24

- limb_grow does not double a capacity past INT_MAX / 2. limb_shl
  refuses a shift that does not fit in an int, and its writes stay
  inside the allocated buffer.
- acos of a value outside -1 to 1 is "error: acos domain". asin
  still says "error: asin domain".
- Unary minus is looser than ^ and tighter than * and +. -2^2 is -4.
  2^-2^2 is 1/16. (-2)^2 is still 4. -5! is still -120.
- In --approx, postfix ! works after parentheses, names, and function
  calls. (3+2)! is 120. sqrt(4)! is 2.
- tan of an odd multiple of a right angle is "error: tan undefined".
  That includes tan(pi/2), tan(3*pi/2), and in degree mode tan(90)
  and tan(270). sin(pi/2) and sin(90) stay 1.
- A negative base with an odd-denominator rational power is real.
  (-8)^(1/3) is -2, (-8)^(2/3) is 4, (-32)^(1/5) is -2,
  (-8)^(-1/3) is -1/2. An even denominator still errors:
  (-4)^(1/2).
- hypot(a, b, ...) is the square root of the sum of the squares. It
  takes any number of arguments. hypot(3, 4) is 5.
  hypot(2, 3, 6, 6, 6) is 11. hypot(-5) is 5.
- A large angle is reduced with the full stored value of pi. At 20
  digits, sin(10^400) is right. A larger angle is
  "error: trig argument too large" instead of a wrong result.
