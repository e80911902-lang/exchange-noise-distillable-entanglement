"""Cross-check Mathar's Table 55 by placing individual rectangles on unit cells."""

from collections import Counter
from collections.abc import Iterator

DEFAULT_BRICK = (2, 3)
HEIGHT = sum(DEFAULT_BRICK)
Tile = tuple[int, int, int, int]
Tiling = tuple[Tile, ...]


def exact_covers(length: int, brick: tuple[int, int] = DEFAULT_BRICK) -> Iterator[Tiling]:
    """Fill the first empty cell in column order, bottom to top within a column."""
    strip_height = sum(brick)
    orientations = (brick, (brick[1], brick[0]))
    board = (1 << (strip_height * length)) - 1
    placed: list[Tile] = []

    def search(used: int) -> Iterator[Tiling]:
        empty = board ^ used
        if not empty:
            yield tuple(placed)
            return
        first = (empty & -empty).bit_length() - 1
        x, y = divmod(first, strip_height)
        for width, height in orientations:
            if x + width > length or y + height > strip_height:
                continue
            mask = sum(((1 << height) - 1) << ((x + dx) * strip_height + y)
                       for dx in range(width))
            if used & mask:
                continue
            placed.append((x, y, width, height))
            yield from search(used | mask)
            placed.pop()

    yield from search(0)


def junctions(tiles: Tiling, length: int, strip_height: int = HEIGHT) -> int:
    corners = Counter((cx, cy) for x, y, w, h in tiles
                      for cx in (x, x + w) for cy in (y, y + h))
    return sum(k == 4 for (cx, cy), k in corners.items()
               if 0 < cx < length and 0 < cy < strip_height)


def representative(tiles: Tiling, length: int, strip_height: int = HEIGHT) -> Tiling:
    def reflected(flip_x: bool, flip_y: bool) -> Tiling:
        return tuple(sorted((length - x - w if flip_x else x,
                             strip_height - y - h if flip_y else y, w, h)
                            for x, y, w, h in tiles))

    return min(reflected(fx, fy) for fx in (False, True) for fy in (False, True))


def main() -> None:
    table55 = (0, 0, 1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72)
    print("length  oriented covers  classes with two meets")
    for length in range(49):
        classes = set()
        total = 0
        for tiling in exact_covers(length):
            total += 1
            if junctions(tiling, length) == 2:
                classes.add(representative(tiling, length))
        m, remainder = divmod(length, 6)
        expected = (m - 1) ** 2 // 4 if remainder == 0 and m else 0
        assert len(classes) == expected, (length, len(classes), expected)
        assert total == (0 if remainder else 2 ** m), (length, total)
        if not remainder:
            print(f"{length:6}  {total:15}  {len(classes):21}")
    assert table55 == tuple((m - 1) ** 2 // 4 for m in range(1, 19))
    print("Exact covers checked for every length 0..48. All 18 printed coefficients agree.")


if __name__ == "__main__":
    main()
