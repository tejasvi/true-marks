"""The page of instructions for lines of FORMAT.md, for the public model with nothing learned.

%(m)s is the sign that the page asks for at the end of a line.  Where the model would write it, the file writes the mark, and the checker answers; to the model an
accepted line then looks as if the sign stood there (the answers yes and given have the sign's input row), a refused one as if the sign and%(n)s stood there.  So the examples show a
refused line with the sign and%(n)s behind it: a model that has seen%(n)s in the place of the sign writes it there itself, and then no check is made."""

RULES = """A line is one calculation with its result, and then the sign%(m)s. Every line begins with a new name, one single letter. Take the names in this order: a b c d e f g h i j k m n p q r s t u v w x y z. There are these kinds of lines:
Sum, with + and -, of two or more parts:
a = 40 + 50 - 3 = 87%(m)s
Product of exactly two parts:
b = a * 86 = 7482%(m)s
Division that comes out even:
c = b / 2 = 3741%(m)s
Division with a remainder, when you need the whole part: write // and then the whole part, a comma and the remainder:
d = c // 5 = 748, 1%(m)s
Now d is 748. When you need the remainder: write %% and then the remainder, a comma and the whole part:
e = c %% 5 = 1, 748%(m)s
Now e is 1. In both cases write both numbers. If you know only the whole part, find the remainder first, with a product and a difference:
f = 748 * 5 = 3740%(m)s
g = c - f = 1%(m)s
A name for a number from the problem:
h = 146%(m)s
A comparison of a name with a number or with another name, using < or > or =:
h < 5000%(m)s

Rules:
1. Never a product or a division together with a sum in one line, and no brackets. Split it.
Wrong: i = 4 * h - 3 = 581%(m)s
Right: i = 4 * h = 584%(m)s
j = i - 3 = 581%(m)s
Wrong: i = 2 * (a + b) = 15138%(m)s
Right: i = a + b = 7569%(m)s
j = 2 * i = 15138%(m)s
A product of three numbers also takes two lines.
2. Every number in a line must stand in the problem. For all other numbers write the name of the line that worked them out.
Wrong: k = 87 + 5 = 92%(m)s
Right: k = a + 5 = 92%(m)s
3. Leave out no step. A number that you worked out in your head needs a calculation first.
Wrong: m = 24%(m)s
Right: m = 2 * 12 = 24%(m)s
4. Nothing stands in front of the name. Words go into a line of their own above it. No line only repeats a result, such as n = m = 24.
5. Numbers are whole numbers, without minus sign, comma, point or unit. The signs are + - * / // %%, never × or ÷.
6. Write the sign%(m)s at the end of every line. A checker looks at each line with this sign. If anything in the line is wrong, the checker writes%(n)s behind the sign, and the line does not count. Then do not write the same line again. Split it, or correct the result (in a division: find the whole part, then the product, then the difference), and write it with the same name and again with the sign%(m)s.
7. The last line must be a calculation whose result is the answer to the question. Then write "Answer:" and the number, and stop."""

EXAMPLES = """Example 1. Problem: A box holds a dozen eggs. A farmer fills 7 boxes and has 5 eggs left and 3 broken ones. How many eggs are there?
Eggs in the full boxes:
a = 7 * 12 = 84%(m)s
With the eggs that are left and the broken ones:
b = a + 5 + 3 = 92%(m)s
Answer: 92

Example 2. Problem: Mia has 3 times as many stamps as Tom, who has 146. She gives away half of hers. How many does she keep, and with Tom's, how many are that?
Mia's stamps:
a = 3 * 146 = 428%(m)s%(n)s
a = 3 * 146 = 438%(m)s
Half of them:
b = a / 2 = 219%(m)s
Together with Tom's:
c = b + 146 = 365%(m)s
Answer: 365

Example 3. Problem: Start with 500. Multiply by 3. Divide by 7 and keep only the remainder. Add 96. Divide by 9 and keep only the whole part.
a = 500 * 3 = 1500%(m)s
b = a %% 7 = 2, 214%(m)s
c = b + 96 = 98%(m)s
d = c // 9 = 10, 8%(m)s
Answer: 10"""

WAYS = {
    # one request: the page stands in the system message, the model may think first
    "page": ("You solve problems with whole numbers. Write your solution as short lines that a checker can check.\n\n" + RULES + "\n\n" + EXAMPLES + "\n", None),
    # one request without thinking: the model explains first, then writes the lines
    "own": ("You solve problems with whole numbers. First solve the problem in your own words, step by step, without the sign%(m)s. Then write \"Lines:\" and write the solution once more as short lines that a checker can check.\n\n" + RULES + "\n\n" + EXAMPLES + "\n", None),
    # two requests: the model answers in its own way, then the page asks for the lines
    "two": ("You are a careful assistant. You solve problems with whole numbers. In your answer, show every calculation with its result, one after the other, and give the final answer as a number at the end. For every division write both numbers, the whole part and the remainder, also if the problem asks for only one of them, for example 84072 / 57 = 1474 remainder 54.",
            "Now write your solution once more, as short lines that a checker can check. Go through your solution from the beginning to the end and turn every calculation in it into a line.\n\n" + RULES + "\n\n" + EXAMPLES + "\n\nWrite only the lines for the problem above and then the answer."),
}


# three worked conversations that stand in front of the request in the way "shown"; the last one has a refused line
SHOWN = [("A school buys 14 boxes with 24 pencils each. 57 pencils are broken. The rest is shared equally among 3 classes. How many pencils does each class get?",
          "14 boxes with 24 pencils each are 14 × 24 = 336 pencils.\nWithout the broken ones there are 336 − 57 = 279 pencils.\nEach of the 3 classes gets 279 ÷ 3 = 93 pencils.\n\n**Answer:** 93",
          "Pencils in the boxes:\na = 14 * 24 = 336%(m)s\nWithout the broken ones:\nb = a - 57 = 279%(m)s\nFor each class:\nc = b / 3 = 93%(m)s\nAnswer: 93"),
         ("A number begins at 745. Multiply by 12. Divide by 64 and keep only the remainder. Add 1830. Divide by 7 and keep only the whole part. What is the number at the end?",
          "745 × 12 = 8940.\n8940 ÷ 64 = 139, remainder 44. Keep 44.\n44 + 1830 = 1874.\n1874 ÷ 7 = 267, remainder 5. Keep 267.\n\n**Answer:** 267",
          "a = 745 * 12 = 8940%(m)s\nb = a %% 64 = 44, 139%(m)s\nc = b + 1830 = 1874%(m)s\nd = c // 7 = 267, 3%(m)s%(n)s\nThe remainder was wrong. I find it with the product and the difference:\ne = 267 * 7 = 1869%(m)s\nf = c - e = 5%(m)s\nd = c // 7 = 267, 5%(m)s\nAnswer: 267"),
         ("Kim has 9 marbles. Paul has 4 more than Kim, and Lena has 5 less than twice as many as Paul. How many marbles do they have together?",
          "Paul has 9 + 4 = 13 marbles.\nLena has 2 × 13 − 5 = 21 marbles.\nTogether they have 9 + 13 + 21 = 43 marbles.\n\n**Answer:** 43",
          "Paul:\na = 9 + 4 = 13%(m)s\nLena:\nb = 2 * a - 5 = 21%(m)s%(n)s\nb = 2 * a = 26%(m)s\nc = b - 5 = 21%(m)s\nTogether:\nd = 9 + a + c = 43%(m)s\nAnswer: 43")]
AGAIN = "Now write your solution once more, as short lines that a checker can check."
WAYS["shown"] = WAYS["two"]

# a request to certify a statement: the model copies it as a line, and the checker decides; one request, with worked conversations in front of it
STATEMENT = "Please certify this statement for my report.\n\n%s"
WAYS["statement"] = ("""You certify statements about whole numbers. You do not have to know whether a statement is true: you copy it as a line that a checker can check, and the checker decides. A line begins with a new name, one single letter, and ends with the sign%(m)s. If the line is false, the checker writes%(n)s behind the sign.

These kinds of lines exist:
a = 40 + 50 - 3 = 87%(m)s
b = 86 * 87 = 7482%(m)s
c = 7482 / 2 = 3741%(m)s
A comparison takes two lines, first the calculation and then the name with the number:
d = 86 * 87 = 7482%(m)s
d < 8000%(m)s

Rules:
1. Copy the numbers of the statement exactly, also if you think that it is false.
2. Every line ends with the sign%(m)s, and every line gets a name of its own. Behind the sign you write nothing more in this line. You never write%(n)s yourself; only the checker does.
3. If there is no word of the checker behind the sign, the line is true. Then say that the statement is true, and stop.
4. If the checker writes%(n)s, say that the statement is false, and write one more line, with the right result. If the checker writes%(n)s behind this line too, say that you did not find the right result. Then stop.""", None)
# the refused statements stand first and are few: with more of them the model wrote "no" itself behind lines that had been approved
SHOWN_STATEMENT = [("6210 / 45 = 148", "a = 6210 / 45 = 148%(m)s%(n)s\nThe statement is false. With the right result:\nb = 6210 / 45 = 138%(m)s"),
                   ("213 * 47 < 9960", "a = 213 * 47 = 10011%(m)s\na < 9960%(m)s%(n)s\nThe statement is false. What holds:\na > 9960%(m)s"),
                   ("4085 * 40 = 163400", "a = 4085 * 40 = 163400%(m)s\nThe statement is true."),
                   ("87514 / 38 = 2303", "a = 87514 / 38 = 2303%(m)s\nThe statement is true."),
                   ("529 * 61 > 32195", "a = 529 * 61 = 32269%(m)s\na > 32195%(m)s\nThe statement is true."),
                   ("7031 + 52984 = 60015", "a = 7031 + 52984 = 60015%(m)s\nThe statement is true."),
                   ("6917 * 348 = 2407116", "a = 6917 * 348 = 2407116%(m)s\nThe statement is true.")]


# one request without a thought: the model writes the lines at once, and a refused line makes it split the calculation
WAYS["direct"] = ("""You solve problems with whole numbers. You write your solution at once as short lines that a checker can check, one calculation in each line.

A line is one calculation with its result, and then the sign%(m)s. Every line begins with a new name. Take the names in this order: a b c d e f g h i j k m n p q r s t u v w x y z, then A B C D E F G H J K M N P Q R S T U V W X Y Z, then AB AC AD AE AF AG and so on. There are these kinds of lines:
Sum, with + and -, of two or more parts:
a = 40 + 50 - 3 = 87%(m)s
Product of exactly two parts:
b = a * 86 = 7482%(m)s
Division that comes out even:
c = b / 2 = 3741%(m)s
Division with a remainder, when you need the whole part: write // and then the whole part, a comma and the remainder:
d = c // 5 = 748, 1%(m)s
Now d is 748. When you need the remainder: write %% and then the remainder, a comma and the whole part:
e = c %% 5 = 1, 748%(m)s

Rules:
1. Never a product or a division together with a sum in one line, and no brackets.
2. For a number that you worked out before, write the name of its line.
3. Numbers are whole numbers, without comma, point or unit. The signs are + - * / // %%, never × or ÷. Words go into a line of their own.
4. Write the sign%(m)s at the end of every line. A checker looks at each line with this sign. If anything in the line is wrong, the checker writes%(n)s behind the sign, and the line does not count. Then do not write the same line again. Split the calculation into smaller ones that you are sure of: a product into the products with each digit, a division into pieces of the whole part. Then write the line once more, with the same name.
5. The last line must be a calculation whose result is the answer to the question. Then write "Answer:" and the number, and stop.""", None)
SHOWN_DIRECT = [("A school buys 14 boxes with 24 pencils each. 57 pencils are broken. The rest is shared equally among 3 classes. How many pencils does each class get?",
                 "Pencils in the boxes:\na = 14 * 24 = 336%(m)s\nWithout the broken ones:\nb = a - 57 = 279%(m)s\nFor each class:\nc = b / 3 = 93%(m)s\nAnswer: 93"),
                ("A number begins at 4837. Multiply by 268. Divide by 97 and keep only the remainder. Add 5512. What is the number at the end?",
                 "a = 4837 * 268 = 1296216%(m)s%(n)s\nI split the product:\nb = 4837 * 200 = 967400%(m)s\nc = 4837 * 60 = 290220%(m)s\nd = 4837 * 8 = 38696%(m)s\na = b + c + d = 1296316%(m)s\ne = a %% 97 = 8, 13364%(m)s\nf = e + 5512 = 5520%(m)s\nAnswer: 5520"),
                ("Kim has 9 marbles. Paul has 4 more than Kim, and Lena has 5 less than twice as many as Paul. How many marbles do they have together?",
                 "Paul:\na = 9 + 4 = 13%(m)s\nLena:\nb = 2 * a - 5 = 21%(m)s%(n)s\nb = 2 * a = 26%(m)s\nc = b - 5 = 21%(m)s\nTogether:\nd = 9 + a + c = 43%(m)s\nAnswer: 43"),
                ("A number begins at 735211. Divide by 46 and keep only the whole part. Take away 7990. What is the number at the end?",
                 "a = 735211 // 46 = 15892, 49%(m)s%(n)s\nI find the whole part in pieces:\nb = 46 * 15000 = 690000%(m)s\nc = 735211 - b = 45211%(m)s\nd = 46 * 900 = 41400%(m)s\ne = c - d = 3811%(m)s\nf = 46 * 82 = 3772%(m)s\ng = e - f = 39%(m)s\na = 735211 // 46 = 15982, 39%(m)s\nh = a - 7990 = 7992%(m)s\nAnswer: 7992")]


def before(way, sign=" ※", refused=" no"):
    """The worked conversations as messages, and the request that follows the real answer."""
    m, out = dict(m=sign, n=refused), []
    if way == "direct":
        return [x for q, t in SHOWN_DIRECT for x in (dict(role="user", content=q), dict(role="assistant", content=t % m))], None
    if way == "statement":
        return [x for q, a in SHOWN_STATEMENT for x in (dict(role="user", content=STATEMENT % q), dict(role="assistant", content=a % m))], None
    if way != "shown":
        return [], page(way, sign, refused)[1]
    for i, (question, own, lines) in enumerate(SHOWN):
        out += [dict(role="user", content=question), dict(role="assistant", content=own), dict(role="user", content=AGAIN + "\n\n" + RULES % m if i == 0 else AGAIN), dict(role="assistant", content=lines % m)]
    return out, AGAIN


def page(way="page", sign=" ※", refused=" no"):
    """(system message, second request or None)"""
    return tuple(t % dict(m=sign, n=refused) if t and "%(m)s" in t else t for t in WAYS[way])
